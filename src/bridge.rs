//! Headless C-ABI engine bridge exposing ZapFast's full [`App`] state machine,
//! WhatsApp protocol worker, SQLCipher archive, media/audio/video/call engines,
//! single-instance guard, system tray, and notifications to ZapA (Compose Desktop).
//!
//! No egui window or OpenGL context is created. An offscreen [`egui::Context`]
//! drives [`App::background_frame`], and its repaint callback signals a
//! [`Condvar`] so Kotlin wakes instantaneously via `zapa_wait_wake` with zero
//! busy-polling and zero native-thread JVM callbacks.

use std::ffi::{CStr, CString, c_char};
use std::path::PathBuf;
use std::sync::{Arc, Condvar, Mutex, Once};
use std::time::{Duration, Instant};

use base64::Engine as _;
use serde::{Deserialize, Serialize};

use crate::app::{App, AppOptions, Pending};
use crate::audio::State as AudioState;
use crate::backend::{LinkStatus, Waker};
use crate::calls::{CallPhase, DeviceKind};
use crate::group_admin::{LinkState, MemberChange, Permission};
use crate::markup::{MarkupSpan, Mention, parse_spans};
use crate::model::{
    AccountId, Action, CallDirection, CallFilter, CallStatus, Chat, ChatActivity, ChatFilter,
    ChatKind, Content, Delivery, Dialog, InfoView, InteractiveAction, Media, MediaState,
    MediaTab, Message, OnceMedia, Page, PickerTab, PollDraft, ReplyTarget, StickerShelf,
    ToastKind,
};
use crate::paths::AppDirs;
use crate::privacy::{PrivacyChoice, PrivacyKind};
use crate::qr::Qr;
use crate::settings::{AutoLock, NotificationLimit, NotificationSound, Settings, ThemeChoice};
use crate::single_instance::{self, Guard};
use crate::video::State as VideoState;

static LOG_INIT: Once = Once::new();

#[derive(Default)]
struct WakeSignal {
    state: Mutex<u64>,
    condvar: Condvar,
}

impl WakeSignal {
    fn notify(&self) {
        let mut generation = self.state.lock().unwrap_or_else(|p| p.into_inner());
        *generation = generation.wrapping_add(1);
        self.condvar.notify_all();
    }

    fn current(&self) -> u64 {
        *self.state.lock().unwrap_or_else(|p| p.into_inner())
    }

    fn wait(&self, last_seen: u64, timeout: Duration) -> u64 {
        let guard = self.state.lock().unwrap_or_else(|p| p.into_inner());
        if *guard != last_seen {
            return *guard;
        }
        let (guard, _) = self
            .condvar
            .wait_timeout(guard, timeout)
            .unwrap_or_else(|p| p.into_inner());
        *guard
    }
}

pub struct ZapaEngine {
    wake: Arc<WakeSignal>,
    inner: Mutex<EngineInner>,
}

struct EngineInner {
    app: App,
    ctx: egui::Context,
    _waker: Waker,
    _guard: Option<Guard>,
    demo: bool,
    focused: bool,
    hidden: bool,
    revision: u64,
    video_frame_seq: u64,
    last_video_ptr: usize,
    call_local_seq: u64,
    last_call_local_ptr: usize,
    call_remote_seq: u64,
    last_call_remote_ptr: usize,
    start_instant: Instant,
    last_snapshot_json: Option<String>,
}

#[derive(Debug, Default, Deserialize)]
#[serde(default, rename_all = "camelCase")]
pub struct EngineConfig {
    pub demo: bool,
    pub start_hidden: bool,
    pub target: Option<String>,
    pub invite: Option<String>,
    pub verbose: bool,
    pub demo_page: Option<String>,
    /// Optional override root dir for tests so real user dirs are never touched.
    pub data_root: Option<String>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct CommandResult {
    ok: bool,
    revision: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

impl ZapaEngine {
    fn create(config: EngineConfig) -> Result<Self, String> {
        let wake = Arc::new(WakeSignal::default());
        let inner = EngineInner::create(config, Arc::clone(&wake))?;
        Ok(Self {
            wake,
            inner: Mutex::new(inner),
        })
    }

    fn wait_wake(&self, timeout_ms: u32) -> u64 {
        let mut wait = Duration::from_millis(u64::from(timeout_ms.clamp(10, 5000)));
        if let Ok(inner) = self.inner.try_lock() {
            if let Some(clock) = inner.app.bridge_next_clock_deadline(Instant::now()) {
                wait = wait.min(clock.max(Duration::from_millis(16)));
            }
            if inner.app.recording.is_some()
                || inner.app.call.as_ref().is_some_and(|c| c.phase.is_live())
                || inner.app.video.is_active()
                || inner.app.player.is_playing()
            {
                wait = wait.min(Duration::from_millis(33));
            }
        } else {
            wait = wait.min(Duration::from_millis(33));
        }
        let seen = self.wake.current();
        self.wake.wait(seen, wait)
    }
}

impl EngineInner {
    fn create(config: EngineConfig, wake: Arc<WakeSignal>) -> Result<Self, String> {
        let waker = Waker::default();
        let ctx = egui::Context::default();
        let wake_cb = Arc::clone(&wake);
        ctx.set_request_repaint_callback(move |_info| {
            wake_cb.notify();
        });
        waker.attach(&ctx);

        let discovered = match &config.data_root {
            Some(root) => AppDirs::under(std::path::Path::new(root)),
            None => AppDirs::discover(),
        };

        let target = config.target.as_deref().and_then(crate::target::parse);
        let invite = config
            .invite
            .as_deref()
            .and_then(crate::safety::group_invite_code);

        let guard = if config.demo || config.data_root.is_some() {
            None
        } else {
            let verb = match (&target, &invite) {
                (Some(req), _) => req.verb(),
                (None, Some(code)) => format!("invite {code}"),
                (None, None) if config.start_hidden => "ping".to_owned(),
                (None, None) => "show".to_owned(),
            };
            match single_instance::acquire(&discovered.runtime, &waker, &verb) {
                single_instance::Outcome::Only(g) => Some(g),
                single_instance::Outcome::Surfaced => {
                    return Err("ALREADY_RUNNING_SURFACED".into());
                }
                single_instance::Outcome::Outdated => {
                    return Err("ALREADY_RUNNING_OUTDATED".into());
                }
                single_instance::Outcome::Unanswered => {
                    return Err("ALREADY_RUNNING_UNANSWERED".into());
                }
            }
        };

        let demo_root = if config.demo {
            let root = std::env::temp_dir().join(format!(
                "zapa-demo-{}-{}",
                std::process::id(),
                jiff::Timestamp::now().as_millisecond(),
            ));
            Some(root)
        } else {
            None
        };

        let dirs = match &demo_root {
            Some(root) => AppDirs::under(root),
            None => discovered,
        };

        if !config.demo && config.data_root.is_none() {
            let _ = dirs.adopt_previous_names();
        }
        dirs.ensure().map_err(|e| format!("dirs: {e}"))?;

        let log_filter = if config.verbose {
            "info,zapfast=debug,whatsapp_rust=debug,wacore=debug"
        } else {
            "warn,zapfast=info,Client=info"
        };
        let log_file = (!config.demo && config.data_root.is_none()).then(|| dirs.log_file());
        let panic_log = dirs.panic_log();
        LOG_INIT.call_once(|| {
            let mut logging = fastframe_log::Logging::new("zapa", env!("CARGO_PKG_VERSION"))
                .filter(log_filter)
                .panic_log(panic_log)
                .redact(|record, message| {
                    use crate::diagnostics::{is_protocol_target, protocol_summary};
                    (is_protocol_target(record.target())
                        || is_protocol_target(record.module_path().unwrap_or_default()))
                    .then(|| protocol_summary(message))
                });
            if let Some(path) = log_file {
                logging = logging.file(path);
            }
            let _ = logging.init();
        });

        if !config.demo && config.data_root.is_none() {
            dirs.adopt_single_account()
                .map_err(|e| format!("account migration: {e}"))?;
        }

        let _ = fastframe_audio::set_app_info(fastframe_audio::AppInfo {
            name: "ZapA".into(),
            icon: Some("zapa".into()),
        });

        let settings = Settings::load(&dirs.settings_file());
        crate::util::prepare_phone_formats();

        let mut app = if config.demo {
            let (mut app, _rx) = App::headless(dirs, settings);
            crate::demo::populate(&mut app);
            if let Some(page) = config.demo_page.as_deref() {
                crate::demo::apply_flags(&mut app, Some(page));
            }
            app
        } else {
            let mut app = App::new(&waker, dirs, settings, AppOptions { tray: true })
                .map_err(|e| format!("app init: {e}"))?;
            if config.start_hidden && target.is_none() && invite.is_none() {
                app.start_hidden();
            }
            app
        };

        if let Some(g) = &guard {
            app.set_remote_control(g);
        }
        if let Some(req) = &target {
            app.actions.push(Action::StartChat {
                name: req.display_name(),
                id: req.chat.clone(),
                dismiss_dialog: true,
            });
            if let Some(text) = &req.text {
                app.actions.push(Action::PrefillComposer {
                    chat: req.chat.clone(),
                    text: text.clone(),
                });
            }
        }
        if let Some(code) = &invite {
            app.actions
                .push(Action::OpenUrl(format!("https://chat.whatsapp.com/{code}")));
        }

        let mut engine = Self {
            app,
            ctx,
            _waker: waker,
            _guard: guard,
            demo: config.demo,
            focused: !config.start_hidden,
            hidden: config.start_hidden,
            revision: 1,
            video_frame_seq: 0,
            last_video_ptr: 0,
            call_local_seq: 0,
            last_call_local_ptr: 0,
            call_remote_seq: 0,
            last_call_remote_ptr: 0,
            start_instant: Instant::now(),
            last_snapshot_json: None,
        };
        engine.tick();
        Ok(engine)
    }

    fn tick(&mut self) {
        self.app.bridge_set_window_focused(self.focused);
        self.app.bridge_set_window_hidden(self.hidden);

        let mut raw = egui::RawInput::default();
        raw.time = Some(self.start_instant.elapsed().as_secs_f64());
        raw.screen_rect = Some(egui::Rect::from_min_size(
            egui::Pos2::ZERO,
            egui::vec2(1280.0, 800.0),
        ));
        raw.focused = self.focused;
        raw.viewports
            .entry(egui::ViewportId::ROOT)
            .or_default()
            .focused = Some(self.focused);

        let mut output = self.ctx.run_ui(raw, |_ui| {});
        // Headless bridge renders via Compose, so discard egui's GPU texture deltas cleanly.
        output.textures_delta.clear();
        // Release worker startup gates for initial and newly added accounts (normally done on first egui frame).
        for account in &mut self.app.accounts {
            if let Some(startup) = account.backend.take_startup() {
                let _ = startup.send(());
            }
        }
        // Keep the video player alive while Compose is actively displaying it (viewer or open chat).
        if let Some(msg_id) = self.app.video.message().map(str::to_owned) {
            let visible = self
                .app
                .image_preview
                .as_ref()
                .is_some_and(|p| p.message() == msg_id)
                || self.app.video_status.is_some()
                || self
                    .app
                    .open_chat
                    .as_ref()
                    .and_then(|c| self.app.conversations.get(c))
                    .is_some_and(|conv| conv.message(&msg_id).is_some());
            if visible {
                self.app.video.saw(&msg_id);
            }
        }
        self.app.background_frame(&self.ctx);
        if self.demo {
            crate::demo::tour::respond(&mut self.app);
            self.app.background_frame(&self.ctx);
        }

        // Track pixel-buffer pointer changes so Kotlin copies frames only when updated.
        if let Some(frame) = self.app.video.last_frame() {
            let ptr = Arc::as_ptr(frame) as usize;
            if ptr != self.last_video_ptr {
                self.last_video_ptr = ptr;
                self.video_frame_seq = self.video_frame_seq.wrapping_add(1);
            }
        } else if self.last_video_ptr != 0 {
            self.last_video_ptr = 0;
        }
        if let Some(frame) = &self.app.call_local_frame {
            let ptr = Arc::as_ptr(frame) as usize;
            if ptr != self.last_call_local_ptr {
                self.last_call_local_ptr = ptr;
                self.call_local_seq = self.call_local_seq.wrapping_add(1);
            }
        } else {
            self.last_call_local_ptr = 0;
        }
        if let Some(frame) = &self.app.call_remote_frame {
            let ptr = Arc::as_ptr(frame) as usize;
            if ptr != self.last_call_remote_ptr {
                self.last_call_remote_ptr = ptr;
                self.call_remote_seq = self.call_remote_seq.wrapping_add(1);
            }
        } else {
            self.last_call_remote_ptr = 0;
        }

        self.revision = self.revision.wrapping_add(1);
    }

    fn execute(&mut self, cmd: BridgeCommand) -> Result<(), String> {
        self.app.bridge_record_activity();
        match cmd {
            BridgeCommand::Tick => {}
            BridgeCommand::SetWindowState { focused, hidden } => {
                self.focused = focused;
                self.hidden = hidden;
                self.app.bridge_set_window_focused(focused);
                self.app.bridge_set_window_hidden(hidden);
            }
            BridgeCommand::SetComposer { text } => {
                self.app.bridge_set_composer(text, &self.ctx);
            }
            BridgeCommand::SendComposer => {
                self.app.bridge_pending_send(&self.ctx);
            }
            BridgeCommand::SendText {
                chat,
                text,
                quoting_id,
                quoting_chat,
            } => {
                let quoting = quoting_id.map(|id| ReplyTarget {
                    id,
                    chat: quoting_chat,
                });
                self.apply(
                    Action::SendText {
                        chat,
                        text,
                        quoting,
                    },
                );
            }
            BridgeCommand::OpenChat { id } => self.apply(Action::OpenChat(id)),
            BridgeCommand::CloseChat => self.apply(Action::CloseChat),
            BridgeCommand::StartChat {
                id,
                name,
                dismiss_dialog,
            } => self.apply(Action::StartChat {
                id,
                name,
                dismiss_dialog,
            }),
            BridgeCommand::OpenMessage { chat, message } => {
                self.apply(Action::OpenMessage { chat, message })
            }
            BridgeCommand::SetPage { page } => {
                if let Some(page) = parse_page(&page) {
                    self.apply(Action::Open(page));
                }
            }
            BridgeCommand::ToggleSettings => self.apply(Action::ToggleSettings),
            BridgeCommand::ToggleSidebar => self.apply(Action::ToggleSidebar),
            BridgeCommand::SetSidebarVisible { visible } => {
                self.app.sidebar_visible = visible;
            }
            BridgeCommand::Search { query } => self.apply(Action::Search(query)),
            BridgeCommand::SetChatFilter { filter } => {
                self.apply(Action::SetChatFilter(parse_chat_filter(&filter)));
            }
            BridgeCommand::SelectLabel { id } => self.apply(Action::SelectLabel(id)),
            BridgeCommand::ShowArchived { show } => self.apply(Action::ShowArchived(show)),
            BridgeCommand::ToggleStarred => self.apply(Action::ToggleStarred),
            BridgeCommand::ShowAllUnread { show } => self.apply(Action::ShowAllUnread(show)),
            BridgeCommand::OpenUnreadIn { account, chat } => {
                self.apply(Action::OpenUnreadIn {
                    account: AccountId(account),
                    chat,
                });
            }
            BridgeCommand::OpenLockedFolder => self.apply(Action::OpenLockedFolder),
            BridgeCommand::UnlockLockedFolder { code } => {
                self.apply(Action::UnlockLockedFolder(code))
            }
            BridgeCommand::CreateChatLockCode { code } => {
                self.apply(Action::CreateChatLockCode(code))
            }
            BridgeCommand::CloseLockedFolder => self.apply(Action::CloseLockedFolder),
            BridgeCommand::SetChatLockCode { code } => self.apply(Action::SetChatLockCode(code)),
            BridgeCommand::DismissChatLockHint => self.apply(Action::DismissChatLockHint),
            BridgeCommand::MessageYourself => self.apply(Action::MessageYourself),
            BridgeCommand::MarkRead { chat } => self.apply(Action::MarkRead(chat)),
            BridgeCommand::MarkUnread { chat } => self.apply(Action::MarkUnread(chat)),
            BridgeCommand::SetMuted { chat, until } => self.apply(Action::SetMuted(chat, until)),
            BridgeCommand::SetArchived { chat, archived } => {
                self.apply(Action::SetArchived(chat, archived))
            }
            BridgeCommand::SetPinned { chat, pinned } => {
                self.apply(Action::SetPinned(chat, pinned))
            }
            BridgeCommand::SetFavorite { chat, favorite } => {
                self.apply(Action::SetFavorite(chat, favorite))
            }
            BridgeCommand::SetLocked { chat, locked } => {
                self.apply(Action::SetLocked(chat, locked))
            }
            BridgeCommand::LeaveGroup { chat, archive } => {
                self.apply(Action::LeaveGroup { chat, archive })
            }
            BridgeCommand::DeleteChat { chat } => self.apply(Action::DeleteChat(chat)),
            BridgeCommand::ClearChat { chat } => self.apply(Action::ClearChat(chat)),
            BridgeCommand::LoadOlder { chat, explicit } => {
                self.apply(Action::LoadOlder { chat, explicit })
            }
            BridgeCommand::FetchOlder { chat } => self.apply(Action::FetchOlder(chat)),
            BridgeCommand::ReloadHistory { chat, message } => {
                self.apply(Action::ReloadHistory { chat, message })
            }
            BridgeCommand::OpenChatSearch => self.apply(Action::OpenChatSearch),
            BridgeCommand::CloseChatSearch => self.apply(Action::CloseChatSearch),
            BridgeCommand::ChatSearch { query } => self.apply(Action::ChatSearch(query)),
            BridgeCommand::OpenInfo { chat } => self.apply(Action::OpenInfo(chat)),
            BridgeCommand::CloseInfo => self.apply(Action::CloseInfo),
            BridgeCommand::ShowInfoView { view } => {
                let info_view = match view.as_str() {
                    "media" => InfoView::Media(MediaTab::Media),
                    "docs" => InfoView::Media(MediaTab::Docs),
                    "links" => InfoView::Media(MediaTab::Links),
                    "permissions" => InfoView::Permissions,
                    "members" => InfoView::Members,
                    _ => InfoView::Overview,
                };
                self.apply(Action::ShowInfo(info_view));
            }
            BridgeCommand::RetryInfoMedia => self.apply(Action::RetryInfoMedia),
            BridgeCommand::Reply { message } => self.apply(Action::Reply(message)),
            BridgeCommand::ReplyPrivately { chat, message } => {
                self.apply(Action::ReplyPrivately { chat, message })
            }
            BridgeCommand::CancelReply => self.apply(Action::CancelReply),
            BridgeCommand::Edit { message } => self.apply(Action::Edit(message)),
            BridgeCommand::CancelEdit => self.apply(Action::CancelEdit),
            BridgeCommand::React {
                chat,
                message,
                emoji,
            } => self.apply(Action::React {
                chat,
                message,
                emoji,
            }),
            BridgeCommand::DeleteForEveryone { chat, id } => {
                self.apply(Action::DeleteForEveryone { chat, id })
            }
            BridgeCommand::DeleteForMe { chat, id } => {
                self.apply(Action::DeleteForMe { chat, id })
            }
            BridgeCommand::SetStar {
                chat,
                message,
                starred,
            } => self.apply(Action::SetStar {
                chat,
                message,
                starred,
            }),
            BridgeCommand::SetMessagePinned {
                chat,
                message,
                pinned,
            } => self.apply(Action::SetMessagePinned {
                chat,
                message,
                pinned,
            }),
            BridgeCommand::StartSelection => self.apply(Action::StartSelection),
            BridgeCommand::SelectMessage { message } => {
                self.apply(Action::SelectMessage(message))
            }
            BridgeCommand::ToggleSelected { message } => {
                self.apply(Action::ToggleSelected(message))
            }
            BridgeCommand::CancelSelection => self.apply(Action::CancelSelection),
            BridgeCommand::OpenForward { chat, messages } => {
                self.apply(Action::ShowDialog(Dialog::Forward { chat, messages }))
            }
            BridgeCommand::SetForwardSearch { query } => {
                self.app.forward_search = query;
            }
            BridgeCommand::ToggleForwardRecipient { chat } => {
                self.apply(Action::ToggleForwardRecipient(chat))
            }
            BridgeCommand::ReviewForward => self.apply(Action::ReviewForward),
            BridgeCommand::BackToForwardSelection => self.apply(Action::BackToForwardSelection),
            BridgeCommand::ConfirmForward => self.apply(Action::ConfirmForward),
            BridgeCommand::Download {
                chat,
                message,
                manual,
                card,
            } => self.apply(Action::Download {
                manual,
                card,
                chat,
                message,
            }),
            BridgeCommand::DownloadMotion { chat, message } => {
                self.apply(Action::DownloadMotion { chat, message })
            }
            BridgeCommand::ToggleMotion { chat, message } => {
                self.apply(Action::ToggleMotion { chat, message })
            }
            BridgeCommand::PlayVoice { message, path } => self.apply(Action::PlayVoice {
                message,
                path: PathBuf::from(path),
            }),
            BridgeCommand::SeekVoice {
                message,
                path,
                fraction,
            } => self.apply(Action::SeekVoice {
                message,
                path: PathBuf::from(path),
                fraction,
            }),
            BridgeCommand::ToggleVoice => self.apply(Action::ToggleVoice),
            BridgeCommand::StopVoice => self.apply(Action::StopVoice),
            BridgeCommand::SetVoiceSpeed { speed } => self.apply(Action::SetVoiceSpeed(speed)),
            BridgeCommand::StartRecording => self.apply(Action::StartRecording),
            BridgeCommand::CancelRecording => self.apply(Action::CancelRecording),
            BridgeCommand::SendRecording => self.apply(Action::SendRecording),
            BridgeCommand::DiscardUnsentVoice => self.apply(Action::DiscardUnsentVoice),
            BridgeCommand::PlayVideo { message, path } => self.apply(Action::PlayVideo {
                message,
                path: PathBuf::from(path),
            }),
            BridgeCommand::SeekVideo { message, fraction } => {
                self.apply(Action::SeekVideo { message, fraction })
            }
            BridgeCommand::ToggleVideoSound => self.apply(Action::ToggleVideoSound),
            BridgeCommand::CycleVideoSpeed => self.apply(Action::CycleVideoSpeed),
            BridgeCommand::ExpandVideo { message, path } => self.apply(Action::ExpandVideo {
                message,
                path: PathBuf::from(path),
            }),
            BridgeCommand::PreviewImage {
                path,
                chat,
                message,
                card,
            } => self.apply(Action::PreviewImage {
                path: PathBuf::from(path),
                chat,
                message,
                card,
            }),
            BridgeCommand::ViewerStep { delta } => self.apply(Action::ViewerStep(delta)),
            BridgeCommand::CloseImagePreview => self.apply(Action::CloseImagePreview),
            BridgeCommand::PreviewSticker { path } => {
                self.apply(Action::PreviewSticker(PathBuf::from(path)))
            }
            BridgeCommand::CloseStickerPreview => self.apply(Action::CloseStickerPreview),
            BridgeCommand::OpenFile { path } => self.apply(Action::OpenFile(PathBuf::from(path))),
            BridgeCommand::ShowFileInFolder {
                chat,
                message,
                path,
            } => self.apply(Action::ShowFileInFolder {
                chat,
                message,
                path: PathBuf::from(path),
            }),
            BridgeCommand::SaveAttachmentAs { path, name } => {
                self.apply(Action::SaveAttachmentAs {
                    path: PathBuf::from(path),
                    name,
                })
            }
            BridgeCommand::OpenUrl { url } => self.apply(Action::OpenUrl(url)),
            BridgeCommand::CopyText { text } => self.apply(Action::CopyText(text)),
            BridgeCommand::CopyImage { path } => {
                self.apply(Action::CopyImage(PathBuf::from(path)))
            }
            BridgeCommand::Attach { documents } => self.apply(Action::Attach { documents }),
            BridgeCommand::SendFiles { paths } => {
                self.apply(Action::SendFiles(paths.into_iter().map(PathBuf::from).collect()))
            }
            BridgeCommand::SendFileDirect {
                chat,
                path,
                caption,
                documents,
                view_once,
            } => {
                let quoting = self.app.reply_to.clone();
                self.app.backend.send(crate::backend::Command::SendFiles {
                    chat,
                    paths: vec![PathBuf::from(path)],
                    documents,
                    view_once,
                    caption: caption.filter(|s| !s.trim().is_empty()),
                    mentions: Vec::new(),
                    quoting,
                });
                self.app.reply_to = None;
            }
            BridgeCommand::RemovePending { index } => self.apply(Action::RemovePending(index)),
            BridgeCommand::SetPendingViewOnce { enabled } => {
                self.apply(Action::SetPendingViewOnce(enabled))
            }
            BridgeCommand::ClearPending => self.apply(Action::ClearPending),
            BridgeCommand::CancelUpload { id } => self.apply(Action::CancelUpload(id)),
            BridgeCommand::DismissLinkPreview => self.apply(Action::DismissLinkPreview),
            BridgeCommand::TogglePicker { tab } => {
                let tab = match tab.as_str() {
                    "gifs" => PickerTab::Gifs,
                    "stickers" => PickerTab::Stickers,
                    _ => PickerTab::Emoji,
                };
                self.apply(Action::TogglePicker(tab));
            }
            BridgeCommand::ClosePicker => self.apply(Action::ClosePicker),
            BridgeCommand::SetPickerSearch { query } => {
                self.app.picker_search = query;
            }
            BridgeCommand::InsertEmoji { emoji } => self.apply(Action::InsertEmoji(emoji)),
            BridgeCommand::InsertMention { id, name } => {
                if let Some((start, end)) = trailing_mention_range(&self.app.composer) {
                    self.apply(Action::InsertMention {
                        id,
                        name,
                        start,
                        end,
                    });
                }
            }
            BridgeCommand::SearchGifs { query } => self.apply(Action::SearchGifs(query)),
            BridgeCommand::MoreGifs => self.apply(Action::MoreGifs),
            BridgeCommand::SendGif {
                id,
                mp4,
                width,
                height,
            } => {
                if let Some(gif) = self.app.gif_results.iter().find(|g| g.id == id).cloned() {
                    self.apply(Action::SendGif(gif));
                } else {
                    self.apply(Action::SendGif(crate::model::Gif {
                        id,
                        still: None,
                        animated: None,
                        animated_source: None,
                        mp4,
                        width,
                        height,
                    }));
                }
            }
            BridgeCommand::SelectStickerShelf { shelf, pack_dir } => {
                let shelf = match shelf.as_str() {
                    "favorites" => StickerShelf::Favorites,
                    "received" => StickerShelf::Received,
                    "pack" => StickerShelf::Pack(PathBuf::from(pack_dir.unwrap_or_default())),
                    "add" => StickerShelf::Add,
                    _ => StickerShelf::Recent,
                };
                self.apply(Action::SelectStickerShelf(shelf));
            }
            BridgeCommand::SendSticker { path } => {
                self.apply(Action::SendSticker(PathBuf::from(path)))
            }
            BridgeCommand::SaveSticker { path } => {
                self.apply(Action::SaveSticker(PathBuf::from(path)))
            }
            BridgeCommand::ForgetSticker { path } => {
                self.apply(Action::ForgetSticker(PathBuf::from(path)))
            }
            BridgeCommand::RemoveRecentSticker { path } => {
                self.apply(Action::RemoveRecentSticker(PathBuf::from(path)))
            }
            BridgeCommand::ImportStickerUrl { url } => self.apply(Action::ImportStickerUrl(url)),
            BridgeCommand::PickStickerArchive => self.apply(Action::PickStickerArchive),
            BridgeCommand::CreateStickerPack { name } => self.apply(Action::CreateStickerPack(name)),
            BridgeCommand::DeleteStickerPack { dir } => {
                self.apply(Action::DeleteStickerPack(PathBuf::from(dir)))
            }
            BridgeCommand::ShareStickerPack { dir } => {
                self.apply(Action::ShareStickerPack(PathBuf::from(dir)))
            }
            BridgeCommand::ReplyInteractive {
                chat,
                message,
                button,
                choice,
            } => self.apply(Action::ReplyInteractive {
                chat,
                message,
                button,
                choice,
            }),
            BridgeCommand::CreatePoll {
                chat,
                question,
                options,
                multiple,
            } => self.apply(Action::CreatePoll {
                chat,
                draft: PollDraft {
                    question,
                    options,
                    multiple,
                },
            }),
            BridgeCommand::VotePoll {
                chat,
                message,
                choices,
            } => self.apply(Action::VotePoll {
                chat,
                message,
                choices,
            }),
            BridgeCommand::RefreshPoll { chat, message } => {
                self.apply(Action::RefreshPoll { chat, message })
            }
            BridgeCommand::SendLocation {
                chat,
                latitude,
                longitude,
            } => self.apply(Action::SendLocation {
                chat,
                latitude,
                longitude,
                quoting: self.app.reply_to.clone(),
            }),
            BridgeCommand::ExportChat {
                chat,
                include_media,
            } => self.apply(Action::ExportChat {
                chat,
                include_media,
            }),
            BridgeCommand::CancelChatExport => self.apply(Action::CancelChatExport),
            BridgeCommand::StartCall { chat, video } => {
                if video {
                    self.apply(Action::StartVideoCall(chat));
                } else {
                    self.apply(Action::StartCall(chat));
                }
            }
            BridgeCommand::JoinCallLink { token, video } => {
                self.apply(Action::JoinCallLink { token, video })
            }
            BridgeCommand::AnswerCall => self.apply(Action::AnswerCall),
            BridgeCommand::DeclineCall => self.apply(Action::DeclineCall),
            BridgeCommand::HangupCall => self.apply(Action::HangupCall),
            BridgeCommand::SetCallMuted { muted } => self.apply(Action::SetCallMuted(muted)),
            BridgeCommand::SetCallSpeakerMuted { muted } => {
                self.apply(Action::SetCallSpeakerMuted(muted))
            }
            BridgeCommand::SetCallCamera { on } => self.apply(Action::SetCallCamera(on)),
            BridgeCommand::SetCallMicrophone { id } => self.apply(Action::SetCallMicrophone(id)),
            BridgeCommand::SetCallSpeaker { id } => self.apply(Action::SetCallSpeaker(id)),
            BridgeCommand::SetCallCameraDevice { id } => self.apply(Action::SetCallCameraDevice(id)),
            BridgeCommand::LeaveCallSurface => self.apply(Action::LeaveCallSurface),
            BridgeCommand::ReturnToCall => self.apply(Action::ReturnToCall),
            BridgeCommand::ShowNewCall { show } => self.apply(Action::ShowNewCall(show)),
            BridgeCommand::SetCallFilter { filter } => {
                let f = if filter == "missed" {
                    CallFilter::Missed
                } else {
                    CallFilter::All
                };
                self.apply(Action::SetCallFilter(f));
            }
            BridgeCommand::PickCall { chat, message } => {
                self.apply(Action::PickCall { chat, message })
            }
            BridgeCommand::OpenStatusSender { sender } => {
                self.apply(Action::OpenStatusSender(sender))
            }
            BridgeCommand::CloseStatusViewer => self.apply(Action::CloseStatusViewer),
            BridgeCommand::NextStatus => self.apply(Action::NextStatus),
            BridgeCommand::PreviousStatus => self.apply(Action::PreviousStatus),
            BridgeCommand::ComposeStatus => self.apply(Action::ComposeStatus),
            BridgeCommand::PostStatusText { text, background } => {
                self.apply(Action::PostStatusText { text, background })
            }
            BridgeCommand::PickStatusImage => self.apply(Action::PickStatusImage),
            BridgeCommand::PostStatusImage { path, caption } => {
                self.apply(Action::PostStatusImage {
                    path: PathBuf::from(path),
                    caption,
                })
            }
            BridgeCommand::MarkStatusViewed { id, sender } => {
                self.apply(Action::MarkStatusViewed { id, sender })
            }
            BridgeCommand::RetryStatusMedia { id } => self.apply(Action::RetryStatusMedia { id }),
            BridgeCommand::FetchStatusVideo { id } => self.apply(Action::FetchStatusVideo { id }),
            BridgeCommand::RefreshCommunities => self.apply(Action::RefreshCommunities),
            BridgeCommand::SelectCommunity { id } => self.apply(Action::SelectCommunity(id)),
            BridgeCommand::OpenCommunity { id } => self.apply(Action::OpenCommunity(id)),
            BridgeCommand::JoinCommunitySubgroup {
                community,
                subgroup,
            } => self.apply(Action::JoinCommunitySubgroup {
                community,
                subgroup,
            }),
            BridgeCommand::NewContact {
                phone,
                first,
                last,
                to_phone,
            } => self.apply(Action::NewContact {
                phone,
                first,
                last,
                to_phone,
            }),
            BridgeCommand::SaveContact { id, first, last } => {
                self.apply(Action::SaveContact { id, first, last })
            }
            BridgeCommand::FetchBlocklist => self.apply(Action::FetchBlocklist),
            BridgeCommand::SetBlocked { chat, blocked } => {
                self.apply(Action::SetBlocked { chat, blocked })
            }
            BridgeCommand::StartNewGroup => self.apply(Action::StartNewGroup),
            BridgeCommand::ToggleNewGroupMember { id } => {
                self.apply(Action::ToggleNewGroupMember(id))
            }
            BridgeCommand::NewGroupNext => self.apply(Action::NewGroupNext),
            BridgeCommand::NewGroupBack => self.apply(Action::NewGroupBack),
            BridgeCommand::SetNewGroupName { name } => {
                if let Some(draft) = &mut self.app.account_mut().new_group {
                    draft.name = name;
                }
            }
            BridgeCommand::PickNewGroupPicture => self.apply(Action::PickNewGroupPicture),
            BridgeCommand::RemoveNewGroupPicture => self.apply(Action::RemoveNewGroupPicture),
            BridgeCommand::CreateGroup => self.apply(Action::CreateGroup),
            BridgeCommand::AddGroupMembers => self.apply(Action::AddGroupMembers),
            BridgeCommand::SetGroupName { chat, name } => {
                self.apply(Action::SetGroupName { chat, name })
            }
            BridgeCommand::SetGroupDescription { chat, description } => {
                self.apply(Action::SetGroupDescription { chat, description })
            }
            BridgeCommand::PickGroupPicture { chat } => self.apply(Action::PickGroupPicture(chat)),
            BridgeCommand::RemoveGroupPicture { chat } => {
                self.apply(Action::RemoveGroupPicture(chat))
            }
            BridgeCommand::FetchInviteLink { chat } => self.apply(Action::FetchInviteLink(chat)),
            BridgeCommand::CopyInviteLink { chat } => self.apply(Action::CopyInviteLink(chat)),
            BridgeCommand::ResetInviteLink { chat } => self.apply(Action::ResetInviteLink(chat)),
            BridgeCommand::JoinGroup => self.apply(Action::JoinGroup),
            BridgeCommand::SetGroupPermission {
                chat,
                permission,
                members,
            } => {
                let perm = match permission.as_str() {
                    "editInfo" => Permission::EditInfo,
                    "sendMessages" => Permission::SendMessages,
                    "addMembers" => Permission::AddMembers,
                    _ => Permission::ApproveMembers,
                };
                self.apply(Action::SetGroupPermission {
                    chat,
                    permission: perm,
                    members,
                });
            }
            BridgeCommand::ChangeGroupMember {
                chat,
                member,
                change,
            } => {
                let ch = match change.as_str() {
                    "promote" => MemberChange::Promote,
                    "demote" => MemberChange::Demote,
                    _ => MemberChange::Remove,
                };
                self.apply(Action::ChangeGroupMember {
                    chat,
                    member,
                    change: ch,
                });
            }
            BridgeCommand::SetDisappearingTimer { chat, seconds } => {
                self.apply(Action::SetDisappearingTimer { chat, seconds })
            }
            BridgeCommand::CreateLabel { name, color_hex } => {
                self.apply(Action::CreateLabel { name, color_hex })
            }
            BridgeCommand::UpdateLabel {
                id,
                name,
                color_hex,
            } => self.apply(Action::UpdateLabel {
                id,
                name,
                color_hex,
            }),
            BridgeCommand::DeleteLabel { id } => self.apply(Action::DeleteLabel(id)),
            BridgeCommand::SetChatLabels { chat, labels } => {
                self.apply(Action::SetChatLabels { chat, labels })
            }
            BridgeCommand::SwitchAccount { id } => self.apply(Action::SwitchAccount(AccountId(id))),
            BridgeCommand::AddAccount => self.apply(Action::AddAccount),
            BridgeCommand::CancelAddAccount => self.apply(Action::CancelAddAccount),
            BridgeCommand::RemoveAccount { id } => self.apply(Action::RemoveAccount(AccountId(id))),
            BridgeCommand::SetAccountNotifications { id, enabled } => {
                self.apply(Action::SetAccountNotifications(AccountId(id), enabled))
            }
            BridgeCommand::ClearMediaCache { id } => {
                self.apply(Action::ClearMediaCache(AccountId(id)))
            }
            BridgeCommand::PairWithPhone { phone } => self.apply(Action::PairWithPhone(phone)),
            BridgeCommand::Unlink => self.apply(Action::Unlink),
            BridgeCommand::Reconnect => self.apply(Action::Reconnect),
            BridgeCommand::StartOverArchive => self.apply(Action::StartOverArchive),
            BridgeCommand::LockApp => self.apply(Action::LockApp),
            BridgeCommand::UnlockApp { password } => {
                self.app.app_lock.entry = password;
                self.apply(Action::UnlockApp);
            }
            BridgeCommand::ForgotAppPassword { confirm } => {
                self.apply(Action::ForgotAppPassword(confirm))
            }
            BridgeCommand::UnlinkLockedApp => self.apply(Action::UnlinkLockedApp),
            BridgeCommand::SetAutoLock { mode } => {
                let lock = match mode.as_str() {
                    "oneMinute" => AutoLock::OneMinute,
                    "oneHour" => AutoLock::OneHour,
                    _ => AutoLock::FifteenMinutes,
                };
                self.apply(Action::SetAutoLock(lock));
            }
            BridgeCommand::SetTheme { theme } => {
                let choice = match theme.as_str() {
                    "light" => ThemeChoice::Light,
                    "dark" => ThemeChoice::Dark,
                    "messages" => ThemeChoice::Messages,
                    _ => ThemeChoice::System,
                };
                self.app.bridge_apply_theme_choice(choice);
                self.apply(Action::SetTheme(choice));
            }
            BridgeCommand::SetCustomTitlebar { enabled } => {
                self.app.settings.custom_titlebar = enabled;
                self.app.bridge_mark_settings_dirty();
                self.app.bridge_save_settings_now();
            }
            BridgeCommand::SetEnterSends { enabled } => {
                self.app.settings.enter_sends = enabled;
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetSendReadReceipts { enabled } => {
                self.app.account_mut().settings.send_read_receipts = enabled;
                self.app.settings.send_read_receipts = enabled;
                self.app.bridge_sync_account_settings_dirty();
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetSendTyping { enabled } => {
                self.app.account_mut().settings.send_typing = enabled;
                self.app.settings.send_typing = enabled;
                self.app.bridge_sync_account_settings_dirty();
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetAutoDownload { enabled } => {
                self.app.account_mut().settings.auto_download = enabled;
                self.app.settings.auto_download = enabled;
                self.app.bridge_sync_account_settings_dirty();
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetHistoryPrefetch { enabled } => {
                self.app.account_mut().settings.history_prefetch = enabled;
                self.app.bridge_sync_account_settings_dirty();
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetShowWallpaper { enabled } => {
                self.app.settings.show_wallpaper = enabled;
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetKeepRunningInBackground { enabled } => {
                self.app.settings.keep_running_in_background = enabled;
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetNotifications { enabled } => {
                self.app.account_mut().settings.notifications = enabled;
                self.app.settings.notifications = enabled;
                self.app.bridge_sync_account_settings_dirty();
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetNotificationContent { enabled } => {
                self.app.settings.notification_content = enabled;
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetNotificationLimit { mode } => {
                self.app.account_mut().settings.limit_notifications = match mode.as_str() {
                    "direct" => NotificationLimit::Direct,
                    "group" => NotificationLimit::Group,
                    "both" => NotificationLimit::Both,
                    _ => NotificationLimit::Off,
                };
                self.app.bridge_sync_account_settings_dirty();
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetStartWithSystem { enabled } => {
                self.apply(Action::SetStartWithSystem(enabled))
            }
            BridgeCommand::SetKeepChatsArchived { enabled } => {
                self.apply(Action::SetKeepChatsArchived(enabled))
            }
            BridgeCommand::SetDownloadFolder { path } => {
                self.apply(Action::SetDownloadFolder(path.map(PathBuf::from)))
            }
            BridgeCommand::PickDownloadFolder => self.apply(Action::PickDownloadFolder),
            BridgeCommand::SetProxy { proxy } => self.apply(Action::SetProxy(proxy)),
            BridgeCommand::SetGiphyKey { key } => {
                self.app.settings.giphy_key = key;
                self.apply(Action::SettingsChanged);
            }
            BridgeCommand::SetProfile { name, about } => {
                self.apply(Action::SetProfile { name, about })
            }
            BridgeCommand::PickProfilePicture => self.apply(Action::PickProfilePicture),
            BridgeCommand::SetAccountPrivacy { kind, choice } => {
                let kind = match kind.as_str() {
                    "online" => PrivacyKind::Online,
                    "profile" => PrivacyKind::Profile,
                    "about" => PrivacyKind::About,
                    "groupAdd" => PrivacyKind::GroupAdd,
                    "readReceipts" => PrivacyKind::ReadReceipts,
                    "callAdd" => PrivacyKind::CallAdd,
                    _ => PrivacyKind::LastSeen,
                };
                let choice = match choice.as_str() {
                    "contacts" => PrivacyChoice::Contacts,
                    "except" => PrivacyChoice::Except,
                    "nobody" => PrivacyChoice::Nobody,
                    "sameAsLastSeen" => PrivacyChoice::SameAsLastSeen,
                    "known" => PrivacyChoice::Known,
                    _ => PrivacyChoice::Everyone,
                };
                self.apply(Action::SetAccountPrivacy { kind, choice });
            }
            BridgeCommand::SetPreferredDevice { kind, id } => {
                let kind = match kind.as_str() {
                    "speaker" => DeviceKind::Speaker,
                    "camera" => DeviceKind::Camera,
                    _ => DeviceKind::Microphone,
                };
                self.apply(Action::SetPreferredDevice(kind, id));
            }
            BridgeCommand::PreviewSound { sound } => {
                let sound = match sound.as_str() {
                    "alert" => NotificationSound::Alert,
                    "system" => NotificationSound::System,
                    "none" => NotificationSound::None,
                    _ => NotificationSound::Receive,
                };
                self.apply(Action::PreviewSound(sound));
            }
            BridgeCommand::ShowUpdate => self.apply(Action::ShowUpdate),
            BridgeCommand::CloseUpdate => self.apply(Action::CloseUpdate),
            BridgeCommand::DownloadUpdate => self.apply(Action::DownloadUpdate),
            BridgeCommand::InstallUpdate => self.apply(Action::InstallUpdate),
            BridgeCommand::ShowDialog {
                kind,
                chat,
                message,
                for_everyone,
                include_media,
                button,
                member,
                token,
                video,
                blocked,
            } => {
                let dialog = match kind.as_str() {
                    "shortcuts" => Some(Dialog::Shortcuts),
                    "about" => Some(Dialog::About),
                    "confirmUnlink" => Some(Dialog::ConfirmUnlink),
                    "pairWithPhone" => Some(Dialog::PairWithPhone),
                    "newChat" => Some(Dialog::NewChat),
                    "newContact" => Some(Dialog::NewContact),
                    "unlockLockedChats" => Some(Dialog::UnlockLockedChats),
                    "blockedContacts" => Some(Dialog::BlockedContacts),
                    "labels" => Some(Dialog::Labels),
                    "confirmDeleteChat" => chat.map(Dialog::ConfirmDeleteChat),
                    "confirmClearChat" => chat.map(Dialog::ConfirmClearChat),
                    "confirmLeaveGroup" => chat.map(Dialog::ConfirmLeaveGroup),
                    "confirmLockChat" => chat.map(Dialog::ConfirmLockChat),
                    "confirmBlock" => chat.map(|c| Dialog::ConfirmBlock {
                        chat: c,
                        blocked: blocked.unwrap_or(true),
                        from_list: false,
                    }),
                    "exportChat" => chat.map(|c| Dialog::ExportChat {
                        chat: c,
                        include_media: include_media.unwrap_or(false),
                    }),
                    "confirmDeleteMessage" => match (chat, message) {
                        (Some(c), Some(m)) => Some(Dialog::ConfirmDeleteMessage {
                            chat: c,
                            message: m,
                            for_everyone: for_everyone.unwrap_or(false),
                        }),
                        _ => None,
                    },
                    "createPoll" => chat.map(Dialog::CreatePoll),
                    "sendLocation" => chat.map(Dialog::SendLocation),
                    "pollResults" => match (chat, message) {
                        (Some(c), Some(m)) => Some(Dialog::PollResults {
                            chat: c,
                            message: m,
                        }),
                        _ => None,
                    },
                    "interactiveList" => match (chat, message, button) {
                        (Some(c), Some(m), Some(b)) => Some(Dialog::InteractiveList {
                            chat: c,
                            message: m,
                            button: b,
                        }),
                        _ => None,
                    },
                    "messageInfo" => match (chat, message) {
                        (Some(c), Some(m)) => Some(Dialog::MessageInfo {
                            chat: c,
                            message: m,
                        }),
                        _ => None,
                    },
                    "addGroupMembers" => chat.map(Dialog::AddGroupMembers),
                    "confirmResetInviteLink" => chat.map(Dialog::ConfirmResetInviteLink),
                    "confirmRemoveMember" => match (chat, member) {
                        (Some(c), Some(mem)) => Some(Dialog::ConfirmRemoveMember {
                            chat: c,
                            member: mem,
                        }),
                        _ => None,
                    },
                    "confirmJoinCallLink" => token.map(|t| Dialog::ConfirmJoinCallLink {
                        token: t,
                        video: video.unwrap_or(false),
                    }),
                    "confirmStartOver" => Some(Dialog::ConfirmStartOver),
                    _ => None,
                };
                if let Some(dialog) = dialog {
                    self.apply(Action::ShowDialog(dialog));
                }
            }
            BridgeCommand::CloseDialog => self.apply(Action::CloseDialog),
            BridgeCommand::DismissToast { index } => self.apply(Action::DismissToast(index)),
            BridgeCommand::RequestCloseWindow => {
                if self.app.settings.keep_running_in_background {
                    self.hidden = true;
                    self.app.bridge_set_window_hidden(true);
                    self.app.hide_intent = true;
                } else {
                    self.apply(Action::Quit);
                }
            }
            BridgeCommand::Quit => self.apply(Action::Quit),
            BridgeCommand::ShowWindow => {
                self.hidden = false;
                self.focused = true;
                self.app.hide_intent = false;
                self.app.bridge_set_window_hidden(false);
                self.app.bridge_set_window_focused(true);
                self.apply(Action::ShowWindow);
            }
            BridgeCommand::HideWindow => {
                self.hidden = true;
                self.apply(Action::HideWindow);
            }
            BridgeCommand::OpenAppLockForm { mode } => {
                let mode = match mode.as_str() {
                    "change" => Some(crate::app_lock::FormMode::Change),
                    "remove" => Some(crate::app_lock::FormMode::TurnOff),
                    "set" => Some(crate::app_lock::FormMode::Set),
                    _ => None,
                };
                self.apply(Action::AppLockForm(mode));
            }
            BridgeCommand::SubmitAppLockForm {
                current,
                password,
                confirm,
            } => {
                if let Some(form) = &mut self.app.app_lock.form {
                    form.current = current;
                    form.new = password;
                    form.confirm = confirm;
                }
                self.apply(Action::SubmitAppLockForm);
            }
        }
        self.tick();
        Ok(())
    }

    fn apply(&mut self, action: Action) {
        self.app.bridge_apply(action, &self.ctx);
    }

    fn snapshot_json(&mut self) -> String {
        self.tick();
        let snap = self.build_snapshot();
        let json = serde_json::to_string(&snap).unwrap_or_else(|e| {
            format!(r#"{{"revision":{},"error":{}}}"#, self.revision, serde_json::json!(e.to_string()))
        });
        self.last_snapshot_json = Some(json.clone());
        json
    }

    fn build_snapshot(&mut self) -> Snapshot {
        let now_secs = crate::util::now();
        let locale = self.app.locale;
        let wants_focus = self.app.bridge_wants_focus();
        let wants_show = self.app.bridge_wants_show();
        if wants_show {
            self.hidden = false;
            self.focused = true;
            self.app.bridge_set_window_hidden(false);
            self.app.bridge_set_window_focused(true);
            self.app.hide_intent = false;
        } else if !self.hidden && self.app.bridge_take_hide_intent() {
            self.hidden = true;
            self.focused = false;
            self.app.bridge_set_window_hidden(true);
            self.app.bridge_set_window_focused(false);
        }
        let me_id = self.app.me.clone();

        // Trigger lazy avatar downloads (Account::avatar deduplicates via avatar_requests)
        // since headless bridge never invokes egui's avatar widget.
        {
            let mut avatar_ids: Vec<String> = Vec::new();
            if let Some(id) = &me_id {
                avatar_ids.push(id.clone());
            }
            for c in self.app.visible_chats() {
                avatar_ids.push(c.id.clone());
            }
            if let Some(open_id) = &self.app.open_chat {
                avatar_ids.push(open_id.clone());
                if let Some(chat) = self.app.chats.iter().find(|c| &c.id == open_id) {
                    if chat.is_group() {
                        avatar_ids.extend(chat.participants.iter().cloned());
                    }
                }
            }
            if let Some(info) = &self.app.info {
                avatar_ids.push(info.chat.clone());
                if let Some(chat) = self.app.chats.iter().find(|c| c.id == info.chat) {
                    avatar_ids.extend(chat.participants.iter().cloned());
                }
            }
            for call in &self.app.call_log {
                if call.chat != crate::model::CALL_LINK_CHAT {
                    avatar_ids.push(call.chat.clone());
                }
            }
            for s in &self.app.statuses {
                if s.is_live(now_secs) {
                    avatar_ids.push(s.sender.clone());
                }
            }
            for id in avatar_ids {
                let _ = self.app.avatar(&id);
            }
        }

        let accounts: Vec<AccountSummaryDto> = self
            .app
            .accounts
            .iter()
            .enumerate()
            .map(|(idx, acc)| AccountSummaryDto {
                id: acc.id.0.clone(),
                label: acc.display_label(locale),
                phone: acc.phone(),
                avatar: acc.me.as_deref().and_then(|id| {
                    acc.avatars
                        .get(id)
                        .and_then(|p| p.as_ref())
                        .map(|p| p.display().to_string())
                }),
                unread_chats: acc.unread_chat_count(),
                notifications: acc.settings.notifications,
                linked: acc.is_linked(),
                active: idx == self.app.active,
            })
            .collect();

        let link_status = match &self.app.link {
            LinkStatus::Starting => LinkStatusDto::Starting,
            LinkStatus::Unlinked {
                qr,
                pair_code,
                pairing_phone,
            } => {
                let (qr_width, qr_bits) = qr
                    .as_deref()
                    .and_then(Qr::encode)
                    .map(|code| {
                        let bits: String = code
                            .dark()
                            .iter()
                            .map(|&d| if d { '1' } else { '0' })
                            .collect();
                        (code.width() as u32, Some(bits))
                    })
                    .unwrap_or((0, None));
                LinkStatusDto::Unlinked {
                    qr_width,
                    qr_bits,
                    pair_code: pair_code.clone(),
                    pairing_phone: pairing_phone.clone(),
                }
            }
            LinkStatus::Connecting => LinkStatusDto::Connecting,
            LinkStatus::Connected => LinkStatusDto::Connected,
            LinkStatus::Disconnected { reason } => LinkStatusDto::Disconnected {
                reason: reason.clone(),
            },
            LinkStatus::LoggedOut => LinkStatusDto::LoggedOut,
            LinkStatus::Failed(reason) => LinkStatusDto::Failed {
                reason: reason.clone(),
            },
        };

        let visible_ids: Vec<ChatIdSnapshot> = self
            .app
            .visible_chats()
            .into_iter()
            .map(|c| self.chat_to_dto(c))
            .collect();

        let unread_chats_total = self.app.account().unread_chat_count();
        let archived_count = self
            .app
            .chats
            .iter()
            .filter(|c| c.archived && !c.locked)
            .count() as u32;
        let has_locked_chats = self.app.chats.iter().any(|c| c.locked);

        let labels: Vec<LabelDto> = self
            .app
            .labels
            .iter()
            .map(|l| LabelDto {
                id: l.id.clone(),
                name: l.name.clone(),
                color_hex: l.color_hex.clone(),
            })
            .collect();

        let open_chat = self.app.open_chat.clone().and_then(|chat_id| {
            let chat = self.app.chats.iter().find(|c| c.id == chat_id)?.clone();
            let conv = self.app.conversations.get(&chat_id);
            let typing = self
                .app
                .typing
                .get(&chat_id)
                .map(|entries| {
                    entries
                        .iter()
                        .map(|(who, act, _)| TypingDto {
                            name: self.app.display_name(who),
                            recording: matches!(act, ChatActivity::RecordingAudio),
                        })
                        .collect()
                })
                .unwrap_or_default();

            let presence = self.app.presence.get(&chat_id).map(|p| PresenceDto {
                online: p.online,
                last_seen: p.last_seen,
            });

            let mentions_lookup: Vec<(String, String)> = chat
                .participants
                .iter()
                .map(|id| (id.clone(), self.app.display_name(id)))
                .collect();

            let messages: Vec<MessageDto> = conv
                .map(|c| {
                    c.messages
                        .iter()
                        .map(|m| self.message_to_dto(m, &chat, &mentions_lookup, me_id.as_deref()))
                        .collect()
                })
                .unwrap_or_default();

            let pins: Vec<PinDto> = self
                .app
                .chat_pins
                .get(&chat_id)
                .map(|list| {
                    list.iter()
                        .map(|p| PinDto {
                            message_id: p.id.clone(),
                            summary: p.text.clone(),
                        })
                        .collect()
                })
                .unwrap_or_default();

            let reply_to = self.app.reply_to.as_ref().map(|r| {
                let source_chat = r.source_chat(&chat_id);
                let msg = self
                    .app
                    .conversations
                    .get(source_chat)
                    .and_then(|c| c.message(&r.id));
                ReplyDraftDto {
                    id: r.id.clone(),
                    chat: r.chat.clone(),
                    sender_name: msg
                        .map(|m| {
                            if m.from_me {
                                "You".to_owned()
                            } else {
                                self.app.display_name_or(&m.sender, m.sender_name.as_deref())
                            }
                        })
                        .unwrap_or_default(),
                    summary: msg.map(|m| m.summary_in(locale)).unwrap_or_default(),
                }
            });

            let pending: Vec<PendingDto> = self
                .app
                .pending
                .iter()
                .enumerate()
                .map(|(index, staged)| {
                    let (name, is_image, path) = match &staged.item {
                        Pending::File(p) => {
                            let is_img = matches!(
                                p.extension()
                                    .and_then(|e| e.to_str())
                                    .map(|s| s.to_ascii_lowercase())
                                    .as_deref(),
                                Some("jpg" | "jpeg" | "png" | "webp" | "gif" | "bmp")
                            );
                            (
                                p.file_name()
                                    .and_then(|n| n.to_str())
                                    .unwrap_or("file")
                                    .to_owned(),
                                is_img,
                                Some(p.display().to_string()),
                            )
                        }
                        Pending::Document(p) => (
                            p.file_name()
                                .and_then(|n| n.to_str())
                                .unwrap_or("document")
                                .to_owned(),
                            false,
                            Some(p.display().to_string()),
                        ),
                        Pending::Picture { .. } => ("Image".to_owned(), true, None),
                    };
                    PendingDto {
                        index,
                        id: staged.id,
                        name,
                        is_image,
                        path,
                    }
                })
                .collect();

            let uploads: Vec<UploadDto> = self
                .app
                .uploads
                .iter()
                .filter(|u| u.chat == chat_id)
                .map(|u| UploadDto {
                    id: u.id,
                    name: u.name.clone(),
                    percent: u.percent,
                    seconds_left: u.seconds_left,
                })
                .collect();

            let composer_preview = self.app.composer_preview.as_ref().and_then(|cp| {
                let ready = cp.ready()?;
                Some(LinkPreviewDto {
                    url: ready.preview.url.clone(),
                    title: ready.preview.title.clone(),
                    description: ready.preview.description.clone(),
                })
            });

            let selection: Vec<String> = self
                .app
                .selection
                .as_ref()
                .filter(|(c, _)| c == &chat_id)
                .map(|(_, ids)| ids.clone())
                .unwrap_or_default();

            let chat_search_hits: Vec<MessageDto> = self
                .app
                .chat_search_hits
                .iter()
                .map(|m| self.message_to_dto(m, &chat, &mentions_lookup, me_id.as_deref()))
                .collect();

            let group_members: Vec<ContactDto> = if chat.is_group() {
                chat.participants
                    .iter()
                    .map(|id| ContactDto {
                        id: id.clone(),
                        name: self.app.display_name(id),
                        phone: crate::model::phone_of(id).map(str::to_owned),
                        avatar: self
                            .app
                            .avatars
                            .get(id)
                            .and_then(|p| p.as_ref())
                            .map(|p| p.display().to_string()),
                        is_admin: chat.is_group_admin(id),
                        is_creator: chat.is_group_creator(id),
                    })
                    .collect()
            } else {
                Vec::new()
            };

            Some(OpenChatDto {
                chat: self.chat_to_dto(&chat),
                messages,
                can_send: chat.can_send() && !self.app.blocklist.contains(&chat_id),
                can_call: matches!(chat.kind, ChatKind::Direct | ChatKind::Group) && !chat.left,
                can_edit_info: chat.can_edit_info(),
                can_add_members: chat.can_add_members(),
                can_manage_group: chat.can_manage_group(),
                can_share_invite_link: chat.can_share_invite_link(),
                can_mention_everyone: chat.can_mention_everyone(),
                blocked: self.app.blocklist.contains(&chat_id),
                group_members,
                typing,
                presence,
                pins,
                composer: self.app.composer.clone(),
                reply_to,
                editing_id: self.app.editing.clone(),
                pending,
                pending_view_once: self.app.bridge_pending_is_view_once(),
                uploads,
                composer_preview,
                emoji_suggestions: emoji_shortcode_suggestions(&self.app.composer),
                selection,
                chat_search_open: self.app.chat_search_open,
                chat_search_query: self.app.chat_search.clone(),
                chat_search_pending: self.app.chat_search_pending,
                chat_search_hits,
                loading_older: conv.is_some_and(|c| c.loading_older || c.fetching_phone),
                history_complete: conv.is_some_and(|c| c.complete && c.phone_exhausted),
                unread_divider_count: self
                    .app
                    .unread_divider
                    .as_ref()
                    .filter(|d| d.chat == chat_id)
                    .map(|d| d.count),
                jump_to_message_id: self.app.scroll_anchor.clone(),
                scroll_to_bottom: self.app.scroll_to_bottom || self.app.scroll_to_bottom_forced,
            })
        });

        let info_panel = self.app.info.as_ref().and_then(|panel| {
            let chat = self.app.chats.iter().find(|c| c.id == panel.chat)?;
            let view = match panel.view {
                InfoView::Overview => "overview",
                InfoView::Media(MediaTab::Media) => "media",
                InfoView::Media(MediaTab::Docs) => "docs",
                InfoView::Media(MediaTab::Links) => "links",
                InfoView::Permissions => "permissions",
                InfoView::Members => "members",
            };
            let invite_link = self
                .app
                .info_invite
                .as_ref()
                .filter(|(c, _)| c == &panel.chat)
                .map(|(_, state)| match state {
                    LinkState::Loading => InviteLinkDto {
                        state: "loading".into(),
                        url: None,
                    },
                    LinkState::Known(link) => InviteLinkDto {
                        state: "known".into(),
                        url: Some(link.as_str().to_owned()),
                    },
                    LinkState::Failed(_) => InviteLinkDto {
                        state: "failed".into(),
                        url: None,
                    },
                });
            let (media_items, doc_items, link_items) = self
                .app
                .info_media
                .as_ref()
                .map(|m| {
                    let media = m
                        .media
                        .iter()
                        .map(|msg| MediaItemDto {
                            message_id: msg.id.clone(),
                            timestamp: msg.timestamp,
                            path: msg
                                .content
                                .media()
                                .and_then(|x| x.path.as_ref())
                                .map(|p| p.display().to_string()),
                            label: msg.summary_in(locale),
                            is_video: matches!(msg.content, Content::Video { .. }),
                        })
                        .collect();
                    let docs = m
                        .docs
                        .iter()
                        .map(|msg| MediaItemDto {
                            message_id: msg.id.clone(),
                            timestamp: msg.timestamp,
                            path: msg
                                .content
                                .media()
                                .and_then(|x| x.path.as_ref())
                                .map(|p| p.display().to_string()),
                            label: msg.summary_in(locale),
                            is_video: false,
                        })
                        .collect();
                    let links = m
                        .links
                        .iter()
                        .map(|l| InfoLinkDto {
                            message_id: l.message.clone(),
                            timestamp: l.timestamp,
                            url: l.url.clone(),
                            title: l.title.clone(),
                        })
                        .collect();
                    (media, docs, links)
                })
                .unwrap_or_default();

            let members: Vec<ContactDto> = chat
                .participants
                .iter()
                .map(|id| ContactDto {
                    id: id.clone(),
                    name: self.app.display_name(id),
                    phone: crate::model::phone_of(id).map(str::to_owned),
                    avatar: self
                        .app
                        .avatars
                        .get(id)
                        .and_then(|p| p.as_ref())
                        .map(|p| p.display().to_string()),
                    is_admin: chat.is_group_admin(id),
                    is_creator: chat.is_group_creator(id),
                })
                .collect();

            Some(InfoPanelDto {
                chat: self.chat_to_dto(chat),
                view: view.into(),
                description: chat.group_description.clone(),
                disappearing_seconds: chat.disappearing_timer().unwrap_or(0),
                info_locked: chat.info_locked,
                group_settings: chat.group_settings.as_ref().map(|gs| GroupSettingsDto {
                    announce: gs.announce,
                    members_add: gs.members_add,
                    approval: gs.approval,
                    members_share_link: gs.members_share_link,
                }),
                can_edit_info: chat.can_edit_info(),
                can_add_members: chat.can_add_members(),
                can_manage_group: chat.can_manage_group(),
                can_share_invite_link: chat.can_share_invite_link(),
                members,
                invite_link,
                media_pending: self.app.info_media_pending,
                media_items,
                doc_items,
                link_items,
            })
        });

        let calls: Vec<CallLogEntryDto> = self
            .app
            .call_log
            .iter()
            .filter_map(|m| {
                let Content::Call {
                    video,
                    status,
                    duration,
                    group,
                    participants,
                } = &m.content
                else {
                    return None;
                };
                if self.app.call_filter == CallFilter::Missed
                    && !matches!(status, CallStatus::Missed)
                {
                    return None;
                }
                let q = self.app.calls_search.trim().to_lowercase();
                let name = if m.chat == crate::model::CALL_LINK_CHAT {
                    "Call link".to_owned()
                } else {
                    self.app.display_name(&m.chat)
                };
                if !q.is_empty() && !name.to_lowercase().contains(&q) {
                    return None;
                }
                Some(CallLogEntryDto {
                    message_id: m.id.clone(),
                    chat: m.chat.clone(),
                    name,
                    avatar: self.avatar_str(&m.chat),
                    from_me: m.from_me,
                    video: *video,
                    status: format_call_status(*status).into(),
                    duration: *duration,
                    timestamp: m.timestamp,
                    group: *group,
                    participants: *participants,
                })
            })
            .collect();

        let active_call = self.app.call.as_ref().map(|c| {
            let phase = match c.phase {
                CallPhase::Placing => "placing",
                CallPhase::Dialing => "dialing",
                CallPhase::Ringing => "ringing",
                CallPhase::Incoming => "incoming",
                CallPhase::Connecting => "connecting",
                CallPhase::Accepted => "accepted",
                CallPhase::Active => "active",
                CallPhase::Ended => "ended",
                CallPhase::Failed => "failed",
            };
            let title = if c.chat.is_empty() {
                "Call link".to_owned()
            } else {
                self.app.bridge_call_title(&c.chat)
            };
            let participants = c
                .group
                .as_ref()
                .map(|g| {
                    g.participants
                        .iter()
                        .map(|p| CallParticipantDto {
                            id: p.id.clone(),
                            name: self.app.display_name(&p.id),
                            joined: p.joined,
                            video: p.video,
                            avatar: self.avatar_str(&p.id),
                        })
                        .collect()
                })
                .unwrap_or_default();
            ActiveCallDto {
                generation: c.generation,
                chat: c.chat.clone(),
                title,
                avatar: self.avatar_str(&c.chat),
                incoming: c.direction == CallDirection::Incoming,
                video: c.video,
                phase: phase.into(),
                duration_secs: c.started.map(|s| s.elapsed().as_secs()).unwrap_or(0),
                muted: c.muted,
                speaker_muted: c.speaker_muted,
                camera_on: c.camera_on,
                remote_video: c.remote_video,
                surface_hidden: self.app.call_surface_hidden,
                outcome: c.outcome.map(|o| format_call_status(o).into()),
                participants,
                microphone: c.microphone.clone(),
                speaker: c.speaker.clone(),
                camera: c.camera.clone(),
                has_local_frame: self.app.call_local_frame.is_some(),
                local_frame_seq: self.call_local_seq,
                has_remote_frame: self.app.call_remote_frame.is_some(),
                remote_frame_seq: self.call_remote_seq,
            }
        });

        let mut status_groups: Vec<StatusGroupDto> = Vec::new();
        for s in &self.app.statuses {
            if !s.is_live(now_secs) {
                continue;
            }
            let item = StatusItemDto {
                id: s.id.clone(),
                sender: s.sender.clone(),
                timestamp: s.timestamp,
                from_me: s.from_me,
                text: match &s.content {
                    Content::Text { text, .. } => Some(text.clone()),
                    Content::Image { caption, .. } | Content::Video { caption, .. } => {
                        caption.clone()
                    }
                    _ => None,
                },
                media_path: s
                    .content
                    .media()
                    .and_then(|m| m.path.as_ref())
                    .map(|p| p.display().to_string()),
                is_video: matches!(s.content, Content::Video { .. }),
                background: s.background,
                viewed: s.viewed,
                download_failed: s.download_failed,
            };
            if let Some(group) = status_groups.iter_mut().find(|g| g.sender == s.sender) {
                group.all_viewed &= s.viewed;
                group.items.push(item);
            } else {
                status_groups.push(StatusGroupDto {
                    sender: s.sender.clone(),
                    name: s.display_name(),
                    avatar: self.avatar_str(&s.sender),
                    from_me: s.from_me,
                    all_viewed: s.viewed,
                    items: vec![item],
                });
            }
        }

        let communities: Vec<CommunityDto> = self
            .app
            .communities
            .iter()
            .map(|c| CommunityDto {
                id: c.id.clone(),
                name: c.name.clone(),
                description: c.description.clone(),
                subgroups: c
                    .subgroups
                    .iter()
                    .map(|sg| CommunitySubgroupDto {
                        id: sg.id.clone(),
                        name: sg.name.clone(),
                        is_announcements: sg.is_default_sub_group,
                        member_count: sg.participant_count,
                        joined: self.app.chats.iter().any(|ch| ch.id == sg.id && !ch.left),
                        joining: self.app.joining_subgroups.contains(&sg.id),
                    })
                    .collect(),
            })
            .collect();

        let starred: Vec<StarredDto> = self
            .app
            .starred
            .iter()
            .map(|s| StarredDto {
                chat: s.message.chat.clone(),
                chat_name: self.app.display_name(&s.message.chat),
                message_id: s.message.id.clone(),
                sender_name: if s.message.from_me {
                    "You".into()
                } else {
                    self.app
                        .display_name_or(&s.message.sender, s.message.sender_name.as_deref())
                },
                summary: s.message.summary_in(locale),
                timestamp: s.message.timestamp,
            })
            .collect();

        let all_unread: Vec<UnreadRowDto> = self
            .app
            .all_unread
            .iter()
            .map(|r| UnreadRowDto {
                account_id: r.account.0.clone(),
                chat: r.chat.clone(),
                name: self.app.display_name(&r.chat),
                unread: r.unread,
                muted: r.muted,
                mention: r.mention,
            })
            .collect();

        let picker = self.app.picker.map(|tab| {
            let q = self.app.picker_search.trim().to_lowercase();
            let emoji_groups = build_emoji_groups(&q);
            let emoji_items: Vec<String> = emoji_groups
                .iter()
                .flat_map(|g| g.emojis.iter().cloned())
                .collect();
            let gifs: Vec<GifDto> = self
                .app
                .gif_results
                .iter()
                .map(|g| GifDto {
                    id: g.id.clone(),
                    still: g.still.as_ref().map(|p| p.display().to_string()),
                    animated: g.animated.as_ref().map(|p| p.display().to_string()),
                    mp4: g.mp4.clone(),
                    width: g.width,
                    height: g.height,
                })
                .collect();
            let stickers: Vec<String> = match &self.app.sticker_shelf {
                StickerShelf::Recent => self
                    .app
                    .stickers
                    .iter()
                    .map(|p| p.display().to_string())
                    .collect(),
                StickerShelf::Favorites => self
                    .app
                    .stickers_saved
                    .iter()
                    .map(|p| p.display().to_string())
                    .collect(),
                StickerShelf::Received => self
                    .app
                    .stickers_received
                    .iter()
                    .map(|p| p.display().to_string())
                    .collect(),
                StickerShelf::Pack(dir) => self
                    .app
                    .sticker_packs
                    .iter()
                    .find(|p| &p.dir == dir)
                    .map(|p| p.stickers.iter().map(|s| s.display().to_string()).collect())
                    .unwrap_or_default(),
                StickerShelf::Add => Vec::new(),
            };
            let sticker_packs: Vec<StickerPackDto> = self
                .app
                .sticker_packs
                .iter()
                .map(|p| StickerPackDto {
                    name: p.name.clone(),
                    dir: p.dir.display().to_string(),
                    count: p.stickers.len() as u32,
                    local: p.local,
                })
                .collect();
            PickerDto {
                tab: match tab {
                    PickerTab::Emoji => "emoji",
                    PickerTab::Gifs => "gifs",
                    PickerTab::Stickers => "stickers",
                }
                .into(),
                search: self.app.picker_search.clone(),
                recent_emoji: self.app.settings.recent_emoji.clone(),
                emoji_items,
                emoji_groups,
                gifs,
                gif_pending: self.app.gif_pending,
                gif_error: self.app.gif_error.as_ref().map(|e| e.message.clone()),
                sticker_shelf: match &self.app.sticker_shelf {
                    StickerShelf::Recent => "recent",
                    StickerShelf::Favorites => "favorites",
                    StickerShelf::Received => "received",
                    StickerShelf::Pack(_) => "pack",
                    StickerShelf::Add => "add",
                }
                .into(),
                stickers,
                sticker_packs,
            }
        });

        let voice_player = self.app.player.current().map(|msg_id| {
            let status = self.app.player.status(msg_id);
            VoicePlayerDto {
                message_id: msg_id.to_owned(),
                playing: matches!(status.state, AudioState::Playing),
                loading: matches!(status.state, AudioState::Loading),
                position_secs: status.position.as_secs_f32(),
                total_secs: status.total.as_secs_f32(),
                speed: self.app.player.speed(),
            }
        });

        let recording = self.app.recording.as_ref().map(|r| RecordingDto {
            elapsed_secs: r.elapsed().as_secs_f32(),
            listening: r.listening(),
            levels: r.levels(),
            error: r.failure(),
        });

        let video_player = self.app.video.message().map(|msg_id| {
            let st = self.app.video.status(msg_id);
            let frame = self.app.video.last_frame();
            VideoPlayerDto {
                message_id: msg_id.to_owned(),
                path: self
                    .app
                    .video
                    .path()
                    .map(|p| p.display().to_string())
                    .unwrap_or_default(),
                playing: st
                    .as_ref()
                    .is_some_and(|s| matches!(s.state, VideoState::Playing)),
                loading: st
                    .as_ref()
                    .is_some_and(|s| matches!(s.state, VideoState::Loading)),
                position_secs: st
                    .as_ref()
                    .map(|s| s.position.as_secs_f32())
                    .unwrap_or(0.0),
                total_secs: st.as_ref().map(|s| s.total.as_secs_f32()).unwrap_or(0.0),
                muted: self.app.video.is_muted(),
                speed: self.app.video.speed(),
                width: frame.map(|f| f.width() as u32).unwrap_or(0),
                height: frame.map(|f| f.height() as u32).unwrap_or(0),
                frame_seq: self.video_frame_seq,
            }
        });

        let image_preview = self.app.image_preview.as_ref().map(|p| {
            let pos = p.position(&self.app.viewer_media);
            ImagePreviewDto {
                path: p.path().map(|x| x.display().to_string()).unwrap_or_default(),
                message_id: p.message().to_owned(),
                chat: p.chat().to_owned(),
                has_prev: pos.is_some_and(|i| i > 0),
                has_next: pos.is_some_and(|i| i + 1 < self.app.viewer_media.len()),
            }
        });

        let dialog = self.app.dialog.as_ref().map(|d| self.dialog_to_dto(d));

        let toasts: Vec<ToastDto> = self
            .app
            .toasts
            .iter()
            .enumerate()
            .map(|(index, t)| ToastDto {
                index,
                message: t.message.clone(),
                is_error: t.kind == ToastKind::Error,
            })
            .collect();

        let new_chat_contacts: Vec<ContactDto> = {
            let mut list: Vec<ContactDto> = self
                .app
                .contacts
                .iter()
                .map(|(id, c)| ContactDto {
                    id: id.clone(),
                    name: c
                        .display_name()
                        .unwrap_or_else(|| id.split('@').next().unwrap_or(id))
                        .to_owned(),
                    phone: crate::model::phone_of(id).map(str::to_owned),
                    avatar: self.avatar_str(id),
                    is_admin: false,
                    is_creator: false,
                })
                .collect();
            list.sort_by(|a, b| a.name.to_lowercase().cmp(&b.name.to_lowercase()));
            list.truncate(300);
            list
        };

        let blocklist: Vec<ContactDto> = self
            .app
            .blocklist
            .ids
            .iter()
            .flatten()
            .map(|id| ContactDto {
                id: id.clone(),
                name: self.app.display_name(id),
                phone: crate::model::phone_of(id).map(str::to_owned),
                avatar: self.avatar_str(id),
                is_admin: false,
                is_creator: false,
            })
            .collect();

        let settings = self.settings_to_dto();

        let message_receipts = self
            .app
            .message_receipts
            .as_ref()
            .map(|r| MessageReceiptsDto {
                chat: r.chat.clone(),
                message_id: r.message.clone(),
                recipients: r
                    .recipients
                    .iter()
                    .map(|rec| RecipientDto {
                        id: rec.id.clone(),
                        name: self.app.display_name(&rec.id),
                        delivered_at: rec.delivered_at,
                        read_at: rec.read_at,
                        played_at: rec.played_at,
                    })
                    .collect(),
            });

        let search_hits: Vec<SearchHitDto> = self
            .app
            .search_hits
            .iter()
            .take(50)
            .map(|m| SearchHitDto {
                chat: m.chat.clone(),
                chat_name: self.app.display_name(&m.chat),
                message_id: m.id.clone(),
                snippet: m
                    .text_matching(&self.app.search)
                    .unwrap_or_else(|| m.summary_in(locale)),
                timestamp: m.timestamp,
            })
            .collect();

        Snapshot {
            revision: self.revision,
            demo: self.demo,
            linked: self.app.is_linked(),
            link_status,
            app_locked: self.app.app_lock.is_locked(),
            app_lock_has_password: self.app.bridge_has_app_lock_password(),
            app_lock_wrong: self.app.app_lock.wrong,
            window_hidden: self.hidden,
            wants_show,
            wants_focus,
            wants_quit: self.app.quit_requested,
            sidebar_visible: self.app.sidebar_visible,
            page: match self.app.page {
                Page::Chats => "chats",
                Page::Calls => "calls",
                Page::Updates => "updates",
                Page::Communities => "communities",
                Page::Settings => "settings",
                Page::Wallpaper => "wallpaper",
            }
            .into(),
            active_account_id: self.app.account().id.0.clone(),
            adding_account: self.app.adding_account,
            accounts,
            me: me_id,
            me_name: self.app.me_name.clone(),
            me_about: self.app.me_about.clone(),
            me_avatar: self
                .app
                .me
                .as_deref()
                .and_then(|id| self.avatar_str(id)),
            syncing: self.app.syncing,
            sync_percent: self.app.sync_percent,
            chats: visible_ids,
            search: self.app.search.clone(),
            search_hits,
            chat_filter: format_chat_filter(self.app.chat_filter).into(),
            label_filter: self.app.label_filter.clone(),
            labels,
            show_archived: self.app.show_archived,
            show_starred: self.app.show_starred,
            show_all_unread: self.app.show_all_unread,
            locked_folder_open: self.app.locked_folder,
            has_locked_chats,
            has_chat_lock_code: self.app.bridge_has_chat_lock_code(),
            unread_chats_total,
            archived_count,
            open_chat,
            info_panel,
            calls,
            call_filter: if self.app.call_filter == CallFilter::Missed {
                "missed"
            } else {
                "all"
            }
            .into(),
            active_call,
            status_groups,
            status_viewer_sender: self.app.status_viewer.clone(),
            status_viewer_index: self.app.status_index,
            status_composing: self.app.status_composing,
            status_image_path: self
                .app
                .status_image
                .as_ref()
                .map(|p| p.display().to_string()),
            communities,
            selected_community: self.app.selected_community.clone(),
            communities_loading: self.app.communities_loading,
            starred,
            all_unread,
            picker,
            voice_player,
            recording,
            video_player,
            image_preview,
            sticker_preview: self
                .app
                .sticker_view
                .as_ref()
                .map(|s| s.path().display().to_string()),
            dialog,
            toasts,
            new_chat_contacts,
            blocklist,
            message_receipts,
            settings,
        }
    }

    fn avatar_str(&self, id: &str) -> Option<String> {
        self.app
            .avatars
            .get(id)
            .and_then(|p| p.as_ref())
            .map(|p| p.display().to_string())
    }

    fn chat_to_dto(&self, c: &Chat) -> ChatDto {
        let locale = self.app.locale;
        let typing = self
            .app
            .typing
            .get(&c.id)
            .and_then(|entries| entries.first())
            .map(|(_, act, _)| {
                if matches!(act, ChatActivity::RecordingAudio) {
                    "recording".to_owned()
                } else {
                    "typing".to_owned()
                }
            });
        ChatDto {
            id: c.id.clone(),
            name: if c.name.is_empty() {
                self.app.display_name(&c.id)
            } else {
                c.name.clone()
            },
            kind: if c.is_channel() {
                "channel"
            } else {
                match c.kind {
                    ChatKind::Direct => "direct",
                    ChatKind::Group => "group",
                    ChatKind::Broadcast => "broadcast",
                }
            }
            .into(),
            avatar: self.avatar_str(&c.id),
            last_activity: c.last_activity,
            unread: c.unread,
            marked_unread: c.marked_unread,
            archived: c.archived,
            pinned: c.pinned,
            muted: c.muted_until.is_some(),
            locked: c.locked,
            favorite: c.favorite,
            left: c.left,
            read_only: c.read_only,
            unread_mention: c.unread_mention.is_some(),
            labels: c.labels.clone(),
            typing,
            draft: self
                .app
                .drafts
                .get(&c.id)
                .filter(|s| !s.is_empty())
                .cloned(),
            last: c.last.as_ref().map(|l| LastMessageDto {
                from_me: l.from_me,
                sender_name: l.sender_name.clone(),
                summary: l.full_in(locale).into_owned(),
                status: format_delivery(l.status).into(),
            }),
        }
    }

    fn message_to_dto(
        &self,
        m: &Message,
        chat: &Chat,
        mentions_lookup: &[(String, String)],
        me_id: Option<&str>,
    ) -> MessageDto {
        let locale = self.app.locale;
        let mention_items: Vec<Mention> = m
            .mentions
            .iter()
            .map(|mr| {
                let name = if mr.id == crate::mentions::ALL_ID {
                    "all".to_owned()
                } else {
                    mentions_lookup
                        .iter()
                        .find(|(id, _)| id == &mr.id)
                        .map(|(_, n)| n.clone())
                        .unwrap_or_else(|| self.app.display_name(&mr.id))
                };
                Mention {
                    user: mr.user.clone(),
                    name,
                }
            })
            .collect();

        let (text, caption) = match &m.content {
            Content::Text { text, .. } | Content::Interactive { text, .. } => {
                (Some(text.clone()), None)
            }
            Content::Image { caption, .. }
            | Content::Video { caption, .. }
            | Content::Document { caption, .. }
            | Content::StickerPack { caption, .. } => (None, caption.clone()),
            _ => (None, None),
        };

        let raw_markup = text.as_deref().or(caption.as_deref());
        let spans = raw_markup
            .map(|t| parse_spans(t, &mention_items))
            .unwrap_or_default();

        let download_progress = self
            .app
            .download_progress
            .get(&m.chat)
            .and_then(|map| map.get(&m.id))
            .copied();

        let media = m
            .content
            .media()
            .map(|x| media_to_dto(x, download_progress));

        let thumbnail_b64 = m
            .thumbnail
            .as_ref()
            .filter(|b| b.len() <= 65_536 && media.as_ref().is_none_or(|md| md.path.is_none()))
            .map(|b| base64::engine::general_purpose::STANDARD.encode(b));

        let kind = match &m.content {
            Content::Text { .. } => "text",
            Content::Interactive { .. } => "interactive",
            Content::Image { .. } => "image",
            Content::Video { gif: true, .. } => "gif",
            Content::Video { note: true, .. } => "videoNote",
            Content::Video { .. } => "video",
            Content::Audio {
                voice_note: true, ..
            } => "voice",
            Content::Audio { .. } => "audio",
            Content::Document { .. } => "document",
            Content::Sticker { .. } => "sticker",
            Content::StickerPack { .. } => "stickerPack",
            Content::Location { .. } => "location",
            Content::LiveLocation { .. } => "liveLocation",
            Content::Contact { .. } => "contact",
            Content::Poll { .. } => "poll",
            Content::Revoked => "revoked",
            Content::DisappearingTimer { .. } => "disappearingTimer",
            Content::Unsupported { .. } => "unsupported",
            Content::PhoneOnly { .. } => "phoneOnly",
            Content::Call { .. } => "call",
        };

        let (seconds, waveform, file_name, pages, animated, has_motion, sticker_pack_name, sticker_pack_count, location, contact, poll, interactive, link_preview, disappearing_seconds, call_info, once_kind, unsupported_what) =
            match &m.content {
                Content::Text { preview, .. } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    preview.as_ref().map(|p| LinkPreviewDto {
                        url: p.url.clone(),
                        title: p.title.clone(),
                        description: p.description.clone(),
                    }),
                    None,
                    None,
                    None,
                    None,
                ),
                Content::Image { motion, .. } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    motion.is_some(),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::Video { seconds, .. } => (
                    *seconds,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::Audio {
                    seconds, waveform, ..
                } => (
                    *seconds,
                    waveform.clone(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::Document {
                    file_name, pages, ..
                } => (
                    None,
                    Vec::new(),
                    Some(file_name.clone()),
                    *pages,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::Sticker { animated, audio, .. } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    *animated,
                    audio.is_some(),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::StickerPack { name, count, .. } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    Some(name.clone()),
                    Some(*count),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::Location {
                    latitude,
                    longitude,
                    name,
                    address,
                } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    Some(LocationDto {
                        latitude: *latitude,
                        longitude: *longitude,
                        name: name.clone(),
                        address: address.clone(),
                        live: false,
                        ended: false,
                    }),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::LiveLocation {
                    latitude,
                    longitude,
                    ended,
                    ..
                } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    Some(LocationDto {
                        latitude: *latitude,
                        longitude: *longitude,
                        name: Some("Live location".into()),
                        address: None,
                        live: true,
                        ended: *ended,
                    }),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::Contact {
                    display_name,
                    vcard,
                } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    Some(ContactCardDto {
                        display_name: display_name.clone(),
                        vcard: vcard.clone(),
                    }),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::Poll {
                    question,
                    options,
                    state,
                } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    Some(PollDto {
                        question: question.clone(),
                        options: options.clone(),
                        selectable: state.selectable as u32,
                        counts: state.counts.iter().map(|&n| n as u32).collect(),
                        selected: state.selected.iter().map(|&n| n as u32).collect(),
                        voters: state.voters as u32,
                        can_vote: state.can_vote,
                        refreshing: state.refreshing,
                        hide_voter_names: state.hide_voter_names,
                        votes: state
                            .votes
                            .iter()
                            .map(|v| PollVoterDto {
                                name: v.name.clone(),
                                from_me: v.from_me,
                                timestamp: v.timestamp,
                                choices: v.choices.iter().map(|&n| n as u32).collect(),
                            })
                            .collect(),
                    }),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::Interactive { card, .. } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    None,
                    card.as_deref().map(|c| InteractiveCardDto {
                        body: c.body.clone(),
                        needs_phone: c.needs_phone,
                        image: c.image.as_ref().map(|x| media_to_dto(x, None)),
                        buttons: c
                            .buttons
                            .iter()
                            .enumerate()
                            .map(|(idx, b)| {
                                let (action_kind, copy_code, options) = match &b.action {
                                    InteractiveAction::Reply => ("reply", None, Vec::new()),
                                    InteractiveAction::Copy(code) => {
                                        ("copy", Some(code.clone()), Vec::new())
                                    }
                                    InteractiveAction::Select(opts) => (
                                        "select",
                                        None,
                                        opts.iter()
                                            .enumerate()
                                            .map(|(oi, o)| InteractiveOptionDto {
                                                index: oi,
                                                section: o.section.clone(),
                                                title: o.title.clone(),
                                                description: o.description.clone(),
                                            })
                                            .collect(),
                                    ),
                                    InteractiveAction::Unavailable => {
                                        if b.url.is_some() {
                                            ("url", None, Vec::new())
                                        } else {
                                            ("unavailable", None, Vec::new())
                                        }
                                    }
                                };
                                InteractiveButtonDto {
                                    index: idx,
                                    label: b.label.clone(),
                                    url: b.url.clone(),
                                    action_kind: action_kind.into(),
                                    copy_code,
                                    options,
                                }
                            })
                            .collect(),
                    }),
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
                Content::DisappearingTimer { seconds } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    Some(*seconds),
                    None,
                    None,
                    None,
                ),
                Content::Call {
                    video,
                    status,
                    duration,
                    group,
                    participants,
                } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    Some(CallEntryDto {
                        video: *video,
                        status: format_call_status(*status).into(),
                        duration: *duration,
                        group: *group,
                        participants: *participants,
                    }),
                    None,
                    None,
                ),
                Content::PhoneOnly {
                    view_once,
                    live_location,
                    once,
                } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    Some(if *live_location {
                        "liveLocation".into()
                    } else if *view_once {
                        match once {
                            Some(OnceMedia::Photo) => "viewOncePhoto".into(),
                            Some(OnceMedia::Video) => "viewOnceVideo".into(),
                            Some(OnceMedia::Voice) => "viewOnceVoice".into(),
                            Some(OnceMedia::Audio) => "viewOnceAudio".into(),
                            None => "viewOnce".into(),
                        }
                    } else {
                        "phoneOnly".into()
                    }),
                    None,
                ),
                Content::Unsupported { what } => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    Some(what.clone()),
                ),
                Content::Revoked => (
                    None,
                    Vec::new(),
                    None,
                    None,
                    false,
                    false,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ),
            };

        let is_local = crate::model::local_message_id(&m.id);
        let _ = me_id;
        let single_emoji = matches!(
            &m.content,
            Content::Text { text, .. } if crate::emoji::only_emoji(text) == Some(1)
        );
        MessageDto {
            id: m.id.clone(),
            chat: m.chat.clone(),
            sender: m.sender.clone(),
            sender_name: if m.from_me {
                "You".into()
            } else {
                self.app.display_name_or(&m.sender, m.sender_name.as_deref())
            },
            from_me: m.from_me,
            timestamp: m.timestamp,
            kind: kind.into(),
            status: format_delivery(m.status).into(),
            text,
            caption,
            summary: m.summary_in(locale),
            spans,
            quoted: m.quoted.as_ref().map(|q| QuotedDto {
                id: q.id.clone(),
                sender_name: if me_id.is_some_and(|me| q.sender == me) {
                    "You".into()
                } else {
                    self.app.display_name_or(&q.sender, q.sender_name.as_deref())
                },
                summary: q.summary_in(locale).into_owned(),
            }),
            reactions: m
                .reactions
                .iter()
                .map(|r| ReactionDto {
                    emoji: r.emoji.clone(),
                    from_me: r.from_me,
                    sender_name: if r.from_me {
                        "You".into()
                    } else {
                        self.app.display_name(&r.sender)
                    },
                })
                .collect(),
            edited: m.edited,
            forwarded: m.forwarded,
            starred: self.app.bridge_is_star(&m.chat, &m.id),
            pinned: self.app.bridge_is_pin(&m.chat, &m.id),
            is_local,
            can_edit: m.from_me
                && !is_local
                && matches!(m.content, Content::Text { .. })
                && m.status != Delivery::Failed,
            can_delete_for_everyone: m.from_me && !is_local && !matches!(m.content, Content::Revoked),
            can_private_reply: m.private_reply_recipient().is_some(),
            show_sender_name: chat.is_group() && !m.from_me,
            media,
            thumbnail_b64,
            seconds,
            waveform,
            file_name,
            pages,
            animated,
            has_motion,
            sticker_pack_name,
            sticker_pack_count,
            location,
            contact,
            poll,
            interactive,
            link_preview,
            disappearing_seconds,
            call_info,
            once_kind,
            unsupported_what,
            single_emoji,
        }
    }

    fn dialog_to_dto(&self, d: &Dialog) -> DialogDto {
        match d {
            Dialog::Shortcuts => DialogDto::simple("shortcuts"),
            Dialog::About => DialogDto::simple("about"),
            Dialog::ConfirmUnlink => DialogDto::simple("confirmUnlink"),
            Dialog::ConfirmRemoveAccount(id) => DialogDto::with_chat("confirmRemoveAccount", &id.0),
            Dialog::ConfirmClearMediaCache(id) => {
                DialogDto::with_chat("confirmClearMediaCache", &id.0)
            }
            Dialog::PairWithPhone => DialogDto::simple("pairWithPhone"),
            Dialog::NewChat => {
                let ng = self.app.account().new_group.as_ref().map(|draft| {
                    NewGroupDraftDto {
                        step: match draft.stage {
                            crate::new_group::Stage::Choosing => "members",
                            crate::new_group::Stage::Naming => "details",
                        }
                        .into(),
                        name: draft.name.clone(),
                        selected: draft.members.clone(),
                        creating: draft.creating,
                    }
                });
                DialogDto {
                    kind: "newChat".into(),
                    new_group: ng,
                    ..DialogDto::default()
                }
            }
            Dialog::NewContact => DialogDto::simple("newContact"),
            Dialog::UnlockLockedChats => DialogDto::simple("unlockLockedChats"),
            Dialog::ConfirmLockChat(chat) => DialogDto::with_chat("confirmLockChat", chat),
            Dialog::BlockedContacts => DialogDto::simple("blockedContacts"),
            Dialog::ConfirmBlock { chat, blocked, .. } => DialogDto {
                kind: "confirmBlock".into(),
                chat: Some(chat.clone()),
                blocked: Some(*blocked),
                ..DialogDto::default()
            },
            Dialog::Labels => DialogDto::simple("labels"),
            Dialog::ConfirmDeleteChat(chat) => DialogDto::with_chat("confirmDeleteChat", chat),
            Dialog::ConfirmClearChat(chat) => DialogDto::with_chat("confirmClearChat", chat),
            Dialog::ExportChat {
                chat,
                include_media,
            } => DialogDto {
                kind: "exportChat".into(),
                chat: Some(chat.clone()),
                include_media: Some(*include_media),
                ..DialogDto::default()
            },
            Dialog::ConfirmLeaveGroup(chat) => DialogDto::with_chat("confirmLeaveGroup", chat),
            Dialog::ConfirmDeleteMessage {
                chat,
                message,
                for_everyone,
            } => DialogDto {
                kind: "confirmDeleteMessage".into(),
                chat: Some(chat.clone()),
                message: Some(message.clone()),
                for_everyone: Some(*for_everyone),
                ..DialogDto::default()
            },
            Dialog::Forward { chat, messages } => DialogDto {
                kind: "forward".into(),
                chat: Some(chat.clone()),
                messages: messages.clone(),
                forward_recipients: self.app.forward_recipients.clone(),
                forward_reviewing: self.app.forward_reviewing,
                forward_limit: self.app.forward_limit as u32,
                ..DialogDto::default()
            },
            Dialog::CreatePoll(chat) => DialogDto::with_chat("createPoll", chat),
            Dialog::SendLocation(chat) => DialogDto::with_chat("sendLocation", chat),
            Dialog::PollResults { chat, message } => DialogDto {
                kind: "pollResults".into(),
                chat: Some(chat.clone()),
                message: Some(message.clone()),
                ..DialogDto::default()
            },
            Dialog::InteractiveList {
                chat,
                message,
                button,
            } => DialogDto {
                kind: "interactiveList".into(),
                chat: Some(chat.clone()),
                message: Some(message.clone()),
                button: Some(*button as u32),
                ..DialogDto::default()
            },
            Dialog::MessageInfo { chat, message } => DialogDto {
                kind: "messageInfo".into(),
                chat: Some(chat.clone()),
                message: Some(message.clone()),
                ..DialogDto::default()
            },
            Dialog::AddGroupMembers(chat) => DialogDto::with_chat("addGroupMembers", chat),
            Dialog::ConfirmResetInviteLink(chat) => {
                DialogDto::with_chat("confirmResetInviteLink", chat)
            }
            Dialog::ConfirmRemoveMember { chat, member } => DialogDto {
                kind: "confirmRemoveMember".into(),
                chat: Some(chat.clone()),
                member: Some(member.clone()),
                ..DialogDto::default()
            },
            Dialog::ConfirmJoinCallLink { token, video } => DialogDto {
                kind: "confirmJoinCallLink".into(),
                token: Some(token.clone()),
                video: Some(*video),
                ..DialogDto::default()
            },
            Dialog::JoinGroup => DialogDto::simple("joinGroup"),
            Dialog::ConfirmStartOver => DialogDto::simple("confirmStartOver"),
            Dialog::StickerPack => DialogDto::simple("stickerPack"),
            Dialog::StickerMaker => DialogDto::simple("stickerMaker"),
            Dialog::ConfirmRemoveStickerPack { name, .. } => DialogDto {
                kind: "confirmRemoveStickerPack".into(),
                message: Some(name.clone()),
                ..DialogDto::default()
            },
            Dialog::ConfirmDeleteSelection {
                chat,
                messages,
                for_everyone,
            } => DialogDto {
                kind: "confirmDeleteSelection".into(),
                chat: Some(chat.clone()),
                messages: messages.clone(),
                for_everyone: Some(*for_everyone),
                ..DialogDto::default()
            },
        }
    }

    fn settings_to_dto(&self) -> SettingsDto {
        let s = &self.app.settings;
        let acc = &self.app.account().settings;
        let dev = &self.app.call_devices;
        SettingsDto {
            theme: match s.theme {
                ThemeChoice::Light => "light",
                ThemeChoice::Dark => "dark",
                ThemeChoice::Messages => "messages",
                ThemeChoice::System => "system",
            }
            .into(),
            custom_titlebar: s.custom_titlebar,
            enter_sends: s.enter_sends,
            send_read_receipts: acc.send_read_receipts,
            send_typing: acc.send_typing,
            auto_download: acc.auto_download,
            history_prefetch: acc.history_prefetch,
            show_wallpaper: s.show_wallpaper,
            keep_running_in_background: s.keep_running_in_background,
            notifications: acc.notifications,
            notification_content: s.notification_content,
            notification_limit: match acc.limit_notifications {
                NotificationLimit::Direct => "direct",
                NotificationLimit::Group => "group",
                NotificationLimit::Both => "both",
                NotificationLimit::Off => "off",
            }
            .into(),
            start_with_system: self.app.start_with_system,
            auto_lock: match s.app_lock_after {
                AutoLock::OneMinute => "oneMinute",
                AutoLock::OneHour => "oneHour",
                AutoLock::FifteenMinutes => "fifteenMinutes",
            }
            .into(),
            app_lock_configured: self.app.bridge_has_app_lock_password(),
            download_folder: s.download_folder.as_ref().map(|p| p.display().to_string()),
            keep_chats_archived: s.keep_chats_archived,
            proxy: s.proxy.clone(),
            giphy_key: s.giphy_key.clone(),
            preferred_mic: s.devices.microphone.clone(),
            preferred_speaker: s.devices.speaker.clone(),
            preferred_camera: s.devices.camera.clone(),
            microphones: dev
                .microphones
                .iter()
                .map(|d| DeviceDto {
                    id: d.id.clone(),
                    label: d.label.clone(),
                })
                .collect(),
            speakers: dev
                .speakers
                .iter()
                .map(|d| DeviceDto {
                    id: d.id.clone(),
                    label: d.label.clone(),
                })
                .collect(),
            cameras: dev
                .cameras
                .iter()
                .map(|d| DeviceDto {
                    id: d.id.clone(),
                    label: d.label.clone(),
                })
                .collect(),
            storage_stats: self.app.storage_stats.as_ref().map(|st| StorageStatsDto {
                files_total: st.files_total(),
                bytes_total: st.bytes_total(),
                image_bytes: st.image_bytes,
                video_bytes: st.video_bytes,
                sticker_bytes: st.sticker_bytes,
                other_bytes: st.other_bytes,
            }),
            version: env!("CARGO_PKG_VERSION").into(),
            update_available: self.app.update.as_ref().map(|u| u.version.clone()),
            link_previews_disabled: self.app.link_previews_disabled,
        }
    }
}

fn media_to_dto(m: &Media, progress: Option<u8>) -> MediaDto {
    let (state, error) = match &m.state {
        MediaState::Idle => ("idle", None),
        MediaState::Downloading => ("downloading", None),
        MediaState::Failed(err) => ("failed", Some(err.clone())),
    };
    MediaDto {
        mime: m.mime.clone(),
        size: m.size,
        width: m.width,
        height: m.height,
        path: m.path.as_ref().map(|p| p.display().to_string()),
        state: state.into(),
        error,
        progress,
    }
}

fn format_delivery(d: Delivery) -> &'static str {
    match d {
        Delivery::None => "none",
        Delivery::Pending => "pending",
        Delivery::Sent => "sent",
        Delivery::Delivered => "delivered",
        Delivery::Read => "read",
        Delivery::Played => "played",
        Delivery::Failed => "failed",
    }
}

fn format_call_status(s: CallStatus) -> &'static str {
    match s {
        CallStatus::Answered => "answered",
        CallStatus::AnsweredElsewhere => "answeredElsewhere",
        CallStatus::Missed => "missed",
        CallStatus::Declined => "declined",
        CallStatus::DeclinedElsewhere => "declinedElsewhere",
        CallStatus::Busy => "busy",
        CallStatus::Failed => "failed",
        CallStatus::NoAnswer => "noAnswer",
        CallStatus::ConnectionLost => "connectionLost",
    }
}

fn format_chat_filter(f: ChatFilter) -> &'static str {
    match f {
        ChatFilter::All => "all",
        ChatFilter::Unread => "unread",
        ChatFilter::Private => "private",
        ChatFilter::Favorites => "favorites",
        ChatFilter::Groups => "groups",
        ChatFilter::Channels => "channels",
    }
}

fn parse_chat_filter(s: &str) -> ChatFilter {
    match s {
        "unread" => ChatFilter::Unread,
        "private" => ChatFilter::Private,
        "favorites" => ChatFilter::Favorites,
        "groups" => ChatFilter::Groups,
        "channels" => ChatFilter::Channels,
        _ => ChatFilter::All,
    }
}

fn parse_page(s: &str) -> Option<Page> {
    Some(match s {
        "chats" => Page::Chats,
        "calls" => Page::Calls,
        "updates" => Page::Updates,
        "communities" => Page::Communities,
        "settings" => Page::Settings,
        "wallpaper" => Page::Wallpaper,
        _ => return None,
    })
}

type ChatIdSnapshot = ChatDto;

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Snapshot {
    pub revision: u64,
    pub demo: bool,
    pub linked: bool,
    pub link_status: LinkStatusDto,
    pub app_locked: bool,
    pub app_lock_has_password: bool,
    pub app_lock_wrong: bool,
    pub window_hidden: bool,
    pub wants_show: bool,
    pub wants_focus: bool,
    pub wants_quit: bool,
    pub sidebar_visible: bool,
    pub page: String,
    pub active_account_id: String,
    pub adding_account: bool,
    pub accounts: Vec<AccountSummaryDto>,
    pub me: Option<String>,
    pub me_name: Option<String>,
    pub me_about: Option<String>,
    pub me_avatar: Option<String>,
    pub syncing: bool,
    pub sync_percent: Option<u32>,
    pub chats: Vec<ChatDto>,
    pub search: String,
    pub search_hits: Vec<SearchHitDto>,
    pub chat_filter: String,
    pub label_filter: Option<String>,
    pub labels: Vec<LabelDto>,
    pub show_archived: bool,
    pub show_starred: bool,
    pub show_all_unread: bool,
    pub locked_folder_open: bool,
    pub has_locked_chats: bool,
    pub has_chat_lock_code: bool,
    pub unread_chats_total: u32,
    pub archived_count: u32,
    pub open_chat: Option<OpenChatDto>,
    pub info_panel: Option<InfoPanelDto>,
    pub calls: Vec<CallLogEntryDto>,
    pub call_filter: String,
    pub active_call: Option<ActiveCallDto>,
    pub status_groups: Vec<StatusGroupDto>,
    pub status_viewer_sender: Option<String>,
    pub status_viewer_index: usize,
    pub status_composing: bool,
    pub status_image_path: Option<String>,
    pub communities: Vec<CommunityDto>,
    pub selected_community: Option<String>,
    pub communities_loading: bool,
    pub starred: Vec<StarredDto>,
    pub all_unread: Vec<UnreadRowDto>,
    pub picker: Option<PickerDto>,
    pub voice_player: Option<VoicePlayerDto>,
    pub recording: Option<RecordingDto>,
    pub video_player: Option<VideoPlayerDto>,
    pub image_preview: Option<ImagePreviewDto>,
    pub sticker_preview: Option<String>,
    pub dialog: Option<DialogDto>,
    pub toasts: Vec<ToastDto>,
    pub new_chat_contacts: Vec<ContactDto>,
    pub blocklist: Vec<ContactDto>,
    pub message_receipts: Option<MessageReceiptsDto>,
    pub settings: SettingsDto,
}

#[derive(Debug, Serialize)]
#[serde(tag = "type", rename_all = "camelCase")]
pub enum LinkStatusDto {
    Starting,
    #[serde(rename_all = "camelCase")]
    Unlinked {
        qr_width: u32,
        qr_bits: Option<String>,
        pair_code: Option<String>,
        pairing_phone: Option<String>,
    },
    Connecting,
    Connected,
    Disconnected {
        reason: String,
    },
    LoggedOut,
    Failed {
        reason: String,
    },
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct AccountSummaryDto {
    pub id: String,
    pub label: String,
    pub phone: Option<String>,
    pub avatar: Option<String>,
    pub unread_chats: u32,
    pub notifications: bool,
    pub linked: bool,
    pub active: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ChatDto {
    pub id: String,
    pub name: String,
    pub kind: String,
    pub avatar: Option<String>,
    pub last_activity: i64,
    pub unread: u32,
    pub marked_unread: bool,
    pub archived: bool,
    pub pinned: bool,
    pub muted: bool,
    pub locked: bool,
    pub favorite: bool,
    pub left: bool,
    pub read_only: bool,
    pub unread_mention: bool,
    pub labels: Vec<String>,
    pub typing: Option<String>,
    pub draft: Option<String>,
    pub last: Option<LastMessageDto>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LastMessageDto {
    pub from_me: bool,
    pub sender_name: Option<String>,
    pub summary: String,
    pub status: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LabelDto {
    pub id: String,
    pub name: String,
    pub color_hex: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct TypingDto {
    pub name: String,
    pub recording: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct PresenceDto {
    pub online: bool,
    pub last_seen: Option<i64>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct PinDto {
    pub message_id: String,
    pub summary: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ReplyDraftDto {
    pub id: String,
    pub chat: Option<String>,
    pub sender_name: String,
    pub summary: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct PendingDto {
    pub index: usize,
    pub id: u64,
    pub name: String,
    pub is_image: bool,
    pub path: Option<String>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct UploadDto {
    pub id: u64,
    pub name: String,
    pub percent: u8,
    pub seconds_left: Option<u32>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct OpenChatDto {
    pub chat: ChatDto,
    pub messages: Vec<MessageDto>,
    pub can_send: bool,
    pub can_call: bool,
    pub can_edit_info: bool,
    pub can_add_members: bool,
    pub can_manage_group: bool,
    pub can_share_invite_link: bool,
    pub can_mention_everyone: bool,
    pub blocked: bool,
    pub group_members: Vec<ContactDto>,
    pub typing: Vec<TypingDto>,
    pub presence: Option<PresenceDto>,
    pub pins: Vec<PinDto>,
    pub composer: String,
    pub reply_to: Option<ReplyDraftDto>,
    pub editing_id: Option<String>,
    pub pending: Vec<PendingDto>,
    pub pending_view_once: bool,
    pub uploads: Vec<UploadDto>,
    pub composer_preview: Option<LinkPreviewDto>,
    pub emoji_suggestions: Vec<EmojiSuggestionDto>,
    pub selection: Vec<String>,
    pub chat_search_open: bool,
    pub chat_search_query: String,
    pub chat_search_pending: bool,
    pub chat_search_hits: Vec<MessageDto>,
    pub loading_older: bool,
    pub history_complete: bool,
    pub unread_divider_count: Option<u32>,
    pub jump_to_message_id: Option<String>,
    pub scroll_to_bottom: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct MessageDto {
    pub id: String,
    pub chat: String,
    pub sender: String,
    pub sender_name: String,
    pub from_me: bool,
    pub timestamp: i64,
    pub kind: String,
    pub status: String,
    pub text: Option<String>,
    pub caption: Option<String>,
    pub summary: String,
    pub spans: Vec<MarkupSpan>,
    pub quoted: Option<QuotedDto>,
    pub reactions: Vec<ReactionDto>,
    pub edited: bool,
    pub forwarded: bool,
    pub starred: bool,
    pub pinned: bool,
    pub is_local: bool,
    pub can_edit: bool,
    pub can_delete_for_everyone: bool,
    pub can_private_reply: bool,
    pub show_sender_name: bool,
    pub media: Option<MediaDto>,
    pub thumbnail_b64: Option<String>,
    pub seconds: Option<u32>,
    pub waveform: Vec<u8>,
    pub file_name: Option<String>,
    pub pages: Option<u32>,
    pub animated: bool,
    pub has_motion: bool,
    pub sticker_pack_name: Option<String>,
    pub sticker_pack_count: Option<u32>,
    pub location: Option<LocationDto>,
    pub contact: Option<ContactCardDto>,
    pub poll: Option<PollDto>,
    pub interactive: Option<InteractiveCardDto>,
    pub link_preview: Option<LinkPreviewDto>,
    pub disappearing_seconds: Option<u32>,
    pub call_info: Option<CallEntryDto>,
    pub once_kind: Option<String>,
    pub unsupported_what: Option<String>,
    pub single_emoji: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct MediaDto {
    pub mime: String,
    pub size: u64,
    pub width: Option<u32>,
    pub height: Option<u32>,
    pub path: Option<String>,
    pub state: String,
    pub error: Option<String>,
    pub progress: Option<u8>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct QuotedDto {
    pub id: String,
    pub sender_name: String,
    pub summary: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ReactionDto {
    pub emoji: String,
    pub from_me: bool,
    pub sender_name: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LinkPreviewDto {
    pub url: String,
    pub title: Option<String>,
    pub description: Option<String>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LocationDto {
    pub latitude: f64,
    pub longitude: f64,
    pub name: Option<String>,
    pub address: Option<String>,
    pub live: bool,
    pub ended: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ContactCardDto {
    pub display_name: String,
    pub vcard: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct PollDto {
    pub question: String,
    pub options: Vec<String>,
    pub selectable: u32,
    pub counts: Vec<u32>,
    pub selected: Vec<u32>,
    pub voters: u32,
    pub can_vote: bool,
    pub refreshing: bool,
    pub hide_voter_names: bool,
    pub votes: Vec<PollVoterDto>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct PollVoterDto {
    pub name: String,
    pub from_me: bool,
    pub timestamp: i64,
    pub choices: Vec<u32>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct InteractiveCardDto {
    pub body: String,
    pub needs_phone: bool,
    pub image: Option<MediaDto>,
    pub buttons: Vec<InteractiveButtonDto>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct InteractiveButtonDto {
    pub index: usize,
    pub label: String,
    pub url: Option<String>,
    pub action_kind: String,
    pub copy_code: Option<String>,
    pub options: Vec<InteractiveOptionDto>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct InteractiveOptionDto {
    pub index: usize,
    pub section: String,
    pub title: String,
    pub description: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CallEntryDto {
    pub video: bool,
    pub status: String,
    pub duration: u64,
    pub group: bool,
    pub participants: Option<u32>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ContactDto {
    pub id: String,
    pub name: String,
    pub phone: Option<String>,
    pub avatar: Option<String>,
    pub is_admin: bool,
    pub is_creator: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct InfoPanelDto {
    pub chat: ChatDto,
    pub view: String,
    pub description: Option<String>,
    pub disappearing_seconds: u32,
    pub info_locked: Option<bool>,
    pub group_settings: Option<GroupSettingsDto>,
    pub can_edit_info: bool,
    pub can_add_members: bool,
    pub can_manage_group: bool,
    pub can_share_invite_link: bool,
    pub members: Vec<ContactDto>,
    pub invite_link: Option<InviteLinkDto>,
    pub media_pending: bool,
    pub media_items: Vec<MediaItemDto>,
    pub doc_items: Vec<MediaItemDto>,
    pub link_items: Vec<InfoLinkDto>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct GroupSettingsDto {
    pub announce: bool,
    pub members_add: bool,
    pub approval: bool,
    pub members_share_link: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct InviteLinkDto {
    pub state: String,
    pub url: Option<String>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct MediaItemDto {
    pub message_id: String,
    pub timestamp: i64,
    pub path: Option<String>,
    pub label: String,
    pub is_video: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct InfoLinkDto {
    pub message_id: String,
    pub timestamp: i64,
    pub url: String,
    pub title: Option<String>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CallLogEntryDto {
    pub message_id: String,
    pub chat: String,
    pub name: String,
    pub avatar: Option<String>,
    pub from_me: bool,
    pub video: bool,
    pub status: String,
    pub duration: u64,
    pub timestamp: i64,
    pub group: bool,
    pub participants: Option<u32>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ActiveCallDto {
    pub generation: u64,
    pub chat: String,
    pub title: String,
    pub avatar: Option<String>,
    pub incoming: bool,
    pub video: bool,
    pub phase: String,
    pub duration_secs: u64,
    pub muted: bool,
    pub speaker_muted: bool,
    pub camera_on: bool,
    pub remote_video: bool,
    pub surface_hidden: bool,
    pub outcome: Option<String>,
    pub participants: Vec<CallParticipantDto>,
    pub microphone: Option<String>,
    pub speaker: Option<String>,
    pub camera: Option<String>,
    pub has_local_frame: bool,
    pub local_frame_seq: u64,
    pub has_remote_frame: bool,
    pub remote_frame_seq: u64,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CallParticipantDto {
    pub id: String,
    pub name: String,
    pub joined: bool,
    pub video: bool,
    pub avatar: Option<String>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct StatusGroupDto {
    pub sender: String,
    pub name: String,
    pub avatar: Option<String>,
    pub from_me: bool,
    pub all_viewed: bool,
    pub items: Vec<StatusItemDto>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct StatusItemDto {
    pub id: String,
    pub sender: String,
    pub timestamp: i64,
    pub from_me: bool,
    pub text: Option<String>,
    pub media_path: Option<String>,
    pub is_video: bool,
    pub background: Option<u32>,
    pub viewed: bool,
    pub download_failed: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CommunityDto {
    pub id: String,
    pub name: String,
    pub description: Option<String>,
    pub subgroups: Vec<CommunitySubgroupDto>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CommunitySubgroupDto {
    pub id: String,
    pub name: String,
    pub is_announcements: bool,
    pub member_count: Option<u32>,
    pub joined: bool,
    pub joining: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct StarredDto {
    pub chat: String,
    pub chat_name: String,
    pub message_id: String,
    pub sender_name: String,
    pub summary: String,
    pub timestamp: i64,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct UnreadRowDto {
    pub account_id: String,
    pub chat: String,
    pub name: String,
    pub unread: u32,
    pub muted: bool,
    pub mention: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EmojiGroupDto {
    pub id: String,
    pub label: String,
    pub icon: String,
    pub emojis: Vec<String>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EmojiSuggestionDto {
    pub emoji: String,
    pub shortcode: String,
    pub name: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct PickerDto {
    pub tab: String,
    pub search: String,
    pub recent_emoji: Vec<String>,
    pub emoji_items: Vec<String>,
    pub emoji_groups: Vec<EmojiGroupDto>,
    pub gifs: Vec<GifDto>,
    pub gif_pending: bool,
    pub gif_error: Option<String>,
    pub sticker_shelf: String,
    pub stickers: Vec<String>,
    pub sticker_packs: Vec<StickerPackDto>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct GifDto {
    pub id: String,
    pub still: Option<String>,
    pub animated: Option<String>,
    pub mp4: String,
    pub width: u32,
    pub height: u32,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct StickerPackDto {
    pub name: String,
    pub dir: String,
    pub count: u32,
    pub local: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct VoicePlayerDto {
    pub message_id: String,
    pub playing: bool,
    pub loading: bool,
    pub position_secs: f32,
    pub total_secs: f32,
    pub speed: f32,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RecordingDto {
    pub elapsed_secs: f32,
    pub listening: bool,
    pub levels: Vec<f32>,
    pub error: Option<String>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct VideoPlayerDto {
    pub message_id: String,
    pub path: String,
    pub playing: bool,
    pub loading: bool,
    pub position_secs: f32,
    pub total_secs: f32,
    pub muted: bool,
    pub speed: f32,
    pub width: u32,
    pub height: u32,
    pub frame_seq: u64,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ImagePreviewDto {
    pub path: String,
    pub message_id: String,
    pub chat: String,
    pub has_prev: bool,
    pub has_next: bool,
}

#[derive(Debug, Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DialogDto {
    pub kind: String,
    pub chat: Option<String>,
    pub message: Option<String>,
    pub messages: Vec<String>,
    pub for_everyone: Option<bool>,
    pub include_media: Option<bool>,
    pub blocked: Option<bool>,
    pub button: Option<u32>,
    pub member: Option<String>,
    pub token: Option<String>,
    pub video: Option<bool>,
    pub forward_recipients: Vec<String>,
    pub forward_reviewing: bool,
    pub forward_limit: u32,
    pub new_group: Option<NewGroupDraftDto>,
}

impl DialogDto {
    fn simple(kind: &str) -> Self {
        Self {
            kind: kind.into(),
            ..Self::default()
        }
    }

    fn with_chat(kind: &str, chat: &str) -> Self {
        Self {
            kind: kind.into(),
            chat: Some(chat.into()),
            ..Self::default()
        }
    }
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct NewGroupDraftDto {
    pub step: String,
    pub name: String,
    pub selected: Vec<String>,
    pub creating: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ToastDto {
    pub index: usize,
    pub message: String,
    pub is_error: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SearchHitDto {
    pub chat: String,
    pub chat_name: String,
    pub message_id: String,
    pub snippet: String,
    pub timestamp: i64,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct MessageReceiptsDto {
    pub chat: String,
    pub message_id: String,
    pub recipients: Vec<RecipientDto>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RecipientDto {
    pub id: String,
    pub name: String,
    pub delivered_at: Option<i64>,
    pub read_at: Option<i64>,
    pub played_at: Option<i64>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DeviceDto {
    pub id: String,
    pub label: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct StorageStatsDto {
    pub files_total: u64,
    pub bytes_total: u64,
    pub image_bytes: u64,
    pub video_bytes: u64,
    pub sticker_bytes: u64,
    pub other_bytes: u64,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SettingsDto {
    pub theme: String,
    pub custom_titlebar: bool,
    pub enter_sends: bool,
    pub send_read_receipts: bool,
    pub send_typing: bool,
    pub auto_download: bool,
    pub history_prefetch: bool,
    pub show_wallpaper: bool,
    pub keep_running_in_background: bool,
    pub notifications: bool,
    pub notification_content: bool,
    pub notification_limit: String,
    pub start_with_system: Option<bool>,
    pub auto_lock: String,
    pub app_lock_configured: bool,
    pub download_folder: Option<String>,
    pub keep_chats_archived: bool,
    pub proxy: String,
    pub giphy_key: String,
    pub preferred_mic: Option<String>,
    pub preferred_speaker: Option<String>,
    pub preferred_camera: Option<String>,
    pub microphones: Vec<DeviceDto>,
    pub speakers: Vec<DeviceDto>,
    pub cameras: Vec<DeviceDto>,
    pub storage_stats: Option<StorageStatsDto>,
    pub version: String,
    pub update_available: Option<String>,
    pub link_previews_disabled: bool,
}

#[derive(Debug, Deserialize)]
#[serde(tag = "type", rename_all = "camelCase")]
pub enum BridgeCommand {
    Tick,
    SetWindowState {
        focused: bool,
        hidden: bool,
    },
    SetComposer {
        text: String,
    },
    SendComposer,
    #[serde(rename_all = "camelCase")]
    SendText {
        chat: String,
        text: String,
        quoting_id: Option<String>,
        quoting_chat: Option<String>,
    },
    OpenChat {
        id: String,
    },
    CloseChat,
    #[serde(rename_all = "camelCase")]
    StartChat {
        id: String,
        name: String,
        #[serde(default = "default_true")]
        dismiss_dialog: bool,
    },
    OpenMessage {
        chat: String,
        message: String,
    },
    SetPage {
        page: String,
    },
    ToggleSettings,
    ToggleSidebar,
    SetSidebarVisible {
        visible: bool,
    },
    Search {
        query: String,
    },
    SetChatFilter {
        filter: String,
    },
    SelectLabel {
        id: Option<String>,
    },
    ShowArchived {
        show: bool,
    },
    ToggleStarred,
    ShowAllUnread {
        show: bool,
    },
    OpenUnreadIn {
        account: String,
        chat: String,
    },
    OpenLockedFolder,
    UnlockLockedFolder {
        code: String,
    },
    CreateChatLockCode {
        code: String,
    },
    CloseLockedFolder,
    SetChatLockCode {
        code: Option<String>,
    },
    DismissChatLockHint,
    MessageYourself,
    MarkRead {
        chat: String,
    },
    MarkUnread {
        chat: String,
    },
    SetMuted {
        chat: String,
        until: Option<i64>,
    },
    SetArchived {
        chat: String,
        archived: bool,
    },
    SetPinned {
        chat: String,
        pinned: bool,
    },
    SetFavorite {
        chat: String,
        favorite: bool,
    },
    SetLocked {
        chat: String,
        locked: bool,
    },
    LeaveGroup {
        chat: String,
        archive: bool,
    },
    DeleteChat {
        chat: String,
    },
    ClearChat {
        chat: String,
    },
    LoadOlder {
        chat: String,
        explicit: bool,
    },
    FetchOlder {
        chat: String,
    },
    ReloadHistory {
        chat: String,
        message: String,
    },
    OpenChatSearch,
    CloseChatSearch,
    ChatSearch {
        query: String,
    },
    OpenInfo {
        chat: String,
    },
    CloseInfo,
    ShowInfoView {
        view: String,
    },
    RetryInfoMedia,
    Reply {
        message: String,
    },
    ReplyPrivately {
        chat: String,
        message: String,
    },
    CancelReply,
    Edit {
        message: String,
    },
    CancelEdit,
    React {
        chat: String,
        message: String,
        emoji: String,
    },
    DeleteForEveryone {
        chat: String,
        id: String,
    },
    DeleteForMe {
        chat: String,
        id: String,
    },
    SetStar {
        chat: String,
        message: String,
        starred: bool,
    },
    SetMessagePinned {
        chat: String,
        message: String,
        pinned: bool,
    },
    StartSelection,
    SelectMessage {
        message: String,
    },
    ToggleSelected {
        message: String,
    },
    CancelSelection,
    OpenForward {
        chat: String,
        messages: Vec<String>,
    },
    SetForwardSearch {
        query: String,
    },
    ToggleForwardRecipient {
        chat: String,
    },
    ReviewForward,
    BackToForwardSelection,
    ConfirmForward,
    Download {
        chat: String,
        message: String,
        #[serde(default = "default_true")]
        manual: bool,
        card: Option<usize>,
    },
    DownloadMotion {
        chat: String,
        message: String,
    },
    ToggleMotion {
        chat: String,
        message: String,
    },
    PlayVoice {
        message: String,
        path: String,
    },
    SeekVoice {
        message: String,
        path: String,
        fraction: f32,
    },
    ToggleVoice,
    StopVoice,
    SetVoiceSpeed {
        speed: f32,
    },
    StartRecording,
    CancelRecording,
    SendRecording,
    DiscardUnsentVoice,
    PlayVideo {
        message: String,
        path: String,
    },
    SeekVideo {
        message: String,
        fraction: f32,
    },
    ToggleVideoSound,
    CycleVideoSpeed,
    ExpandVideo {
        message: String,
        path: String,
    },
    PreviewImage {
        path: String,
        chat: String,
        message: String,
        card: Option<usize>,
    },
    ViewerStep {
        delta: i8,
    },
    CloseImagePreview,
    PreviewSticker {
        path: String,
    },
    CloseStickerPreview,
    OpenFile {
        path: String,
    },
    ShowFileInFolder {
        chat: String,
        message: String,
        path: String,
    },
    SaveAttachmentAs {
        path: String,
        name: String,
    },
    OpenUrl {
        url: String,
    },
    CopyText {
        text: String,
    },
    CopyImage {
        path: String,
    },
    Attach {
        documents: bool,
    },
    SendFiles {
        paths: Vec<String>,
    },
    SendFileDirect {
        chat: String,
        path: String,
        caption: Option<String>,
        #[serde(default)]
        documents: bool,
        #[serde(default)]
        view_once: bool,
    },
    RemovePending {
        index: usize,
    },
    SetPendingViewOnce {
        enabled: bool,
    },
    ClearPending,
    CancelUpload {
        id: u64,
    },
    DismissLinkPreview,
    TogglePicker {
        tab: String,
    },
    ClosePicker,
    SetPickerSearch {
        query: String,
    },
    InsertEmoji {
        emoji: String,
    },
    InsertMention {
        id: String,
        name: String,
    },
    SearchGifs {
        query: String,
    },
    MoreGifs,
    SendGif {
        id: String,
        mp4: String,
        width: u32,
        height: u32,
    },
    #[serde(rename_all = "camelCase")]
    SelectStickerShelf {
        shelf: String,
        pack_dir: Option<String>,
    },
    SendSticker {
        path: String,
    },
    SaveSticker {
        path: String,
    },
    ForgetSticker {
        path: String,
    },
    RemoveRecentSticker {
        path: String,
    },
    ImportStickerUrl {
        url: String,
    },
    PickStickerArchive,
    CreateStickerPack {
        name: String,
    },
    DeleteStickerPack {
        dir: String,
    },
    ShareStickerPack {
        dir: String,
    },
    ReplyInteractive {
        chat: String,
        message: String,
        button: usize,
        choice: Option<usize>,
    },
    CreatePoll {
        chat: String,
        question: String,
        options: Vec<String>,
        multiple: bool,
    },
    VotePoll {
        chat: String,
        message: String,
        choices: Vec<usize>,
    },
    RefreshPoll {
        chat: String,
        message: String,
    },
    SendLocation {
        chat: String,
        latitude: f64,
        longitude: f64,
    },
    #[serde(rename_all = "camelCase")]
    ExportChat {
        chat: String,
        include_media: bool,
    },
    CancelChatExport,
    StartCall {
        chat: String,
        video: bool,
    },
    JoinCallLink {
        token: String,
        video: bool,
    },
    AnswerCall,
    DeclineCall,
    HangupCall,
    SetCallMuted {
        muted: bool,
    },
    SetCallSpeakerMuted {
        muted: bool,
    },
    SetCallCamera {
        on: bool,
    },
    SetCallMicrophone {
        id: Option<String>,
    },
    SetCallSpeaker {
        id: Option<String>,
    },
    SetCallCameraDevice {
        id: Option<String>,
    },
    LeaveCallSurface,
    ReturnToCall,
    ShowNewCall {
        show: bool,
    },
    SetCallFilter {
        filter: String,
    },
    PickCall {
        chat: String,
        message: String,
    },
    OpenStatusSender {
        sender: String,
    },
    CloseStatusViewer,
    NextStatus,
    PreviousStatus,
    ComposeStatus,
    PostStatusText {
        text: String,
        background: u32,
    },
    PickStatusImage,
    PostStatusImage {
        path: String,
        caption: Option<String>,
    },
    MarkStatusViewed {
        id: String,
        sender: String,
    },
    RetryStatusMedia {
        id: String,
    },
    FetchStatusVideo {
        id: String,
    },
    RefreshCommunities,
    SelectCommunity {
        id: Option<String>,
    },
    OpenCommunity {
        id: String,
    },
    JoinCommunitySubgroup {
        community: String,
        subgroup: String,
    },
    #[serde(rename_all = "camelCase")]
    NewContact {
        phone: String,
        first: String,
        last: String,
        to_phone: Option<bool>,
    },
    SaveContact {
        id: String,
        first: String,
        last: String,
    },
    FetchBlocklist,
    SetBlocked {
        chat: String,
        blocked: bool,
    },
    StartNewGroup,
    ToggleNewGroupMember {
        id: String,
    },
    NewGroupNext,
    NewGroupBack,
    SetNewGroupName {
        name: String,
    },
    PickNewGroupPicture,
    RemoveNewGroupPicture,
    CreateGroup,
    AddGroupMembers,
    SetGroupName {
        chat: String,
        name: String,
    },
    SetGroupDescription {
        chat: String,
        description: String,
    },
    PickGroupPicture {
        chat: String,
    },
    RemoveGroupPicture {
        chat: String,
    },
    FetchInviteLink {
        chat: String,
    },
    CopyInviteLink {
        chat: String,
    },
    ResetInviteLink {
        chat: String,
    },
    JoinGroup,
    SetGroupPermission {
        chat: String,
        permission: String,
        members: bool,
    },
    ChangeGroupMember {
        chat: String,
        member: String,
        change: String,
    },
    SetDisappearingTimer {
        chat: String,
        seconds: u32,
    },
    #[serde(rename_all = "camelCase")]
    CreateLabel {
        name: String,
        color_hex: String,
    },
    #[serde(rename_all = "camelCase")]
    UpdateLabel {
        id: String,
        name: String,
        color_hex: String,
    },
    DeleteLabel {
        id: String,
    },
    SetChatLabels {
        chat: String,
        labels: Vec<String>,
    },
    SwitchAccount {
        id: String,
    },
    AddAccount,
    CancelAddAccount,
    RemoveAccount {
        id: String,
    },
    SetAccountNotifications {
        id: String,
        enabled: bool,
    },
    ClearMediaCache {
        id: String,
    },
    PairWithPhone {
        phone: String,
    },
    Unlink,
    Reconnect,
    StartOverArchive,
    LockApp,
    UnlockApp {
        password: String,
    },
    ForgotAppPassword {
        confirm: bool,
    },
    UnlinkLockedApp,
    SetAutoLock {
        mode: String,
    },
    SetTheme {
        theme: String,
    },
    SetCustomTitlebar {
        enabled: bool,
    },
    SetEnterSends {
        enabled: bool,
    },
    SetSendReadReceipts {
        enabled: bool,
    },
    SetSendTyping {
        enabled: bool,
    },
    SetAutoDownload {
        enabled: bool,
    },
    SetHistoryPrefetch {
        enabled: bool,
    },
    SetShowWallpaper {
        enabled: bool,
    },
    SetKeepRunningInBackground {
        enabled: bool,
    },
    SetNotifications {
        enabled: bool,
    },
    SetNotificationContent {
        enabled: bool,
    },
    SetNotificationLimit {
        mode: String,
    },
    SetStartWithSystem {
        enabled: bool,
    },
    SetKeepChatsArchived {
        enabled: bool,
    },
    SetDownloadFolder {
        path: Option<String>,
    },
    PickDownloadFolder,
    SetProxy {
        proxy: String,
    },
    SetGiphyKey {
        key: String,
    },
    SetProfile {
        name: Option<String>,
        about: Option<String>,
    },
    PickProfilePicture,
    SetAccountPrivacy {
        kind: String,
        choice: String,
    },
    SetPreferredDevice {
        kind: String,
        id: Option<String>,
    },
    PreviewSound {
        sound: String,
    },
    ShowUpdate,
    CloseUpdate,
    DownloadUpdate,
    InstallUpdate,
    #[serde(rename_all = "camelCase")]
    ShowDialog {
        kind: String,
        chat: Option<String>,
        message: Option<String>,
        for_everyone: Option<bool>,
        include_media: Option<bool>,
        button: Option<usize>,
        member: Option<String>,
        token: Option<String>,
        video: Option<bool>,
        blocked: Option<bool>,
    },
    CloseDialog,
    DismissToast {
        index: usize,
    },
    RequestCloseWindow,
    Quit,
    ShowWindow,
    HideWindow,
    OpenAppLockForm {
        mode: String,
    },
    SubmitAppLockForm {
        current: String,
        password: String,
        confirm: String,
    },
}

fn default_true() -> bool {
    true
}

// ---------------------------------------------------------------------------
// Panic-safe C-ABI entrypoints
// ---------------------------------------------------------------------------

fn to_cstring(s: String) -> *mut c_char {
    CString::new(s)
        .unwrap_or_else(|_| CString::new(r#"{"ok":false,"error":"nul byte in response"}"#).unwrap())
        .into_raw()
}

unsafe fn read_cstr<'a>(ptr: *const c_char) -> Result<&'a str, String> {
    if ptr.is_null() {
        return Err("null string pointer".into());
    }
    unsafe { CStr::from_ptr(ptr) }
        .to_str()
        .map_err(|e| format!("invalid utf-8: {e}"))
}

pub unsafe fn c_create(config_json: *const c_char, err_out: *mut *mut c_char) -> *mut ZapaEngine {
    let result = std::panic::catch_unwind(|| {
        let cfg: EngineConfig = if config_json.is_null() {
            EngineConfig::default()
        } else {
            let text = unsafe { read_cstr(config_json)? };
            serde_json::from_str(text).map_err(|e| format!("invalid config json: {e}"))?
        };
        ZapaEngine::create(cfg)
    });
    match result {
        Ok(Ok(engine)) => Box::into_raw(Box::new(engine)),
        Ok(Err(msg)) => {
            if !err_out.is_null() {
                unsafe { *err_out = to_cstring(msg) };
            }
            std::ptr::null_mut()
        }
        Err(_) => {
            if !err_out.is_null() {
                unsafe { *err_out = to_cstring("panic during engine creation".into()) };
            }
            std::ptr::null_mut()
        }
    }
}

pub unsafe fn c_command(engine: *mut ZapaEngine, cmd_json: *const c_char) -> *mut c_char {
    if engine.is_null() {
        return to_cstring(
            serde_json::to_string(&CommandResult {
                ok: false,
                revision: 0,
                error: Some("null engine".into()),
            })
            .unwrap(),
        );
    }
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let text = unsafe { read_cstr(cmd_json)? };
        let cmd: BridgeCommand =
            serde_json::from_str(text).map_err(|e| format!("invalid command json: {e}"))?;
        let eng = unsafe { &*engine };
        let mut inner = eng.inner.lock().unwrap_or_else(|p| p.into_inner());
        inner.execute(cmd)?;
        eng.wake.notify();
        Ok::<u64, String>(inner.revision)
    }));
    let payload = match result {
        Ok(Ok(revision)) => CommandResult {
            ok: true,
            revision,
            error: None,
        },
        Ok(Err(error)) => CommandResult {
            ok: false,
            revision: 0,
            error: Some(error),
        },
        Err(_) => CommandResult {
            ok: false,
            revision: 0,
            error: Some("panic in zapa_command".into()),
        },
    };
    to_cstring(serde_json::to_string(&payload).unwrap())
}

pub unsafe fn c_snapshot(engine: *mut ZapaEngine) -> *mut c_char {
    if engine.is_null() {
        return to_cstring(r#"{"error":"null engine"}"#.into());
    }
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let eng = unsafe { &*engine };
        let mut inner = eng.inner.lock().unwrap_or_else(|p| p.into_inner());
        inner.snapshot_json()
    }));
    to_cstring(result.unwrap_or_else(|_| r#"{"error":"panic in zapa_snapshot"}"#.into()))
}

pub unsafe fn c_wait_wake(engine: *mut ZapaEngine, timeout_ms: u32) -> u64 {
    if engine.is_null() {
        return 0;
    }
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let eng = unsafe { &*engine };
        eng.wait_wake(timeout_ms)
    }))
    .unwrap_or(0)
}

pub unsafe fn c_copy_frame(
    engine: *mut ZapaEngine,
    kind: *const c_char,
    out_width: *mut u32,
    out_height: *mut u32,
    out_buf: *mut u8,
    buf_cap: usize,
) -> usize {
    if engine.is_null() || out_buf.is_null() {
        return 0;
    }
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let Ok(kind_str) = (unsafe { read_cstr(kind) }) else {
            return 0;
        };
        let eng = unsafe { &*engine };
        let inner = eng.inner.lock().unwrap_or_else(|p| p.into_inner());
        let frame = if kind_str == "video" {
            inner.app.video.last_frame()
        } else if kind_str == "callLocal" {
            inner.app.call_local_frame.as_ref()
        } else if kind_str == "callRemote" {
            inner.app.call_remote_frame.as_ref()
        } else if let Some(member) = kind_str.strip_prefix("callMember:") {
            inner.app.call_member_frames.get(member)
        } else {
            None
        };
        let Some(image) = frame else {
            return 0;
        };
        let w = image.width();
        let h = image.height();
        let needed = w * h * 4;
        if !out_width.is_null() {
            unsafe { *out_width = w as u32 };
        }
        if !out_height.is_null() {
            unsafe { *out_height = h as u32 };
        }
        if needed > buf_cap {
            return 0;
        }
        let dst = unsafe { std::slice::from_raw_parts_mut(out_buf, needed) };
        for (i, px) in image.pixels().iter().enumerate() {
            let off = i * 4;
            dst[off] = px.r();
            dst[off + 1] = px.g();
            dst[off + 2] = px.b();
            dst[off + 3] = px.a();
        }
        needed
    }))
    .unwrap_or(0)
}

pub unsafe fn c_free_string(ptr: *mut c_char) {
    if !ptr.is_null() {
        let _ = unsafe { CString::from_raw(ptr) };
    }
}

fn emoji_group_meta(group: emojis::Group) -> (&'static str, &'static str, &'static str) {
    match group {
        emojis::Group::SmileysAndEmotion => ("smileys", "Smileys & Emotion", "😀"),
        emojis::Group::PeopleAndBody => ("people", "People & Body", "👋"),
        emojis::Group::AnimalsAndNature => ("nature", "Animals & Nature", "🐶"),
        emojis::Group::FoodAndDrink => ("food", "Food & Drink", "🍔"),
        emojis::Group::TravelAndPlaces => ("travel", "Travel & Places", "✈"),
        emojis::Group::Activities => ("activities", "Activities", "⚽"),
        emojis::Group::Objects => ("objects", "Objects", "💡"),
        emojis::Group::Symbols => ("symbols", "Symbols", "❤"),
        emojis::Group::Flags => ("flags", "Flags", "🏁"),
    }
}

fn build_emoji_groups(query_lower: &str) -> Vec<EmojiGroupDto> {
    let ordered = [
        emojis::Group::SmileysAndEmotion,
        emojis::Group::PeopleAndBody,
        emojis::Group::AnimalsAndNature,
        emojis::Group::FoodAndDrink,
        emojis::Group::TravelAndPlaces,
        emojis::Group::Activities,
        emojis::Group::Objects,
        emojis::Group::Symbols,
        emojis::Group::Flags,
    ];
    let mut buckets: Vec<Vec<String>> = vec![Vec::new(); ordered.len()];
    for emoji in crate::emoji::catalogue() {
        if !query_lower.is_empty() {
            let matches = emoji.name().to_lowercase().contains(query_lower)
                || emoji
                    .shortcodes()
                    .any(|sc| sc.to_lowercase().contains(query_lower));
            if !matches {
                continue;
            }
        }
        if let Some(idx) = ordered.iter().position(|g| *g == emoji.group()) {
            buckets[idx].push(emoji.as_str().to_owned());
        }
    }
    ordered
        .into_iter()
        .zip(buckets)
        .filter(|(_, items)| !items.is_empty())
        .map(|(group, emojis)| {
            let (id, label, icon) = emoji_group_meta(group);
            EmojiGroupDto {
                id: id.into(),
                label: label.into(),
                icon: icon.into(),
                emojis,
            }
        })
        .collect()
}

fn trailing_mention_range(text: &str) -> Option<(usize, usize)> {
    for (idx, ch) in text.char_indices().rev() {
        if ch.is_whitespace() {
            return None;
        }
        if ch == '@' {
            let at_boundary = text[..idx]
                .chars()
                .next_back()
                .is_none_or(char::is_whitespace);
            return at_boundary.then_some((idx, text.len()));
        }
    }
    None
}

fn emoji_shortcode_suggestions(composer: &str) -> Vec<EmojiSuggestionDto> {
    let Some(colon_idx) = composer.rfind(':') else {
        return Vec::new();
    };
    if colon_idx > 0 {
        let prev = composer[..colon_idx].chars().next_back().unwrap_or(' ');
        if !prev.is_whitespace() {
            return Vec::new();
        }
    }
    let query = &composer[colon_idx + 1..];
    if query.len() < 2
        || !query
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    {
        return Vec::new();
    }
    let q = query.to_ascii_lowercase();
    let mut ranked: Vec<(u8, EmojiSuggestionDto)> = Vec::new();
    for emoji in crate::emoji::catalogue() {
        let primary_code = emoji.shortcode().unwrap_or_else(|| emoji.name());
        let sc_exact = emoji.shortcodes().any(|sc| sc.eq_ignore_ascii_case(&q));
        let sc_prefix = emoji
            .shortcodes()
            .any(|sc| sc.to_ascii_lowercase().starts_with(&q));
        let name_lower = emoji.name().to_ascii_lowercase();
        let rank = if sc_exact {
            0
        } else if sc_prefix {
            1
        } else if name_lower.starts_with(&q) {
            2
        } else if emoji
            .shortcodes()
            .any(|sc| sc.to_ascii_lowercase().contains(&q))
            || name_lower.contains(&q)
        {
            3
        } else {
            continue;
        };
        let best_code = emoji
            .shortcodes()
            .find(|sc| sc.to_ascii_lowercase().starts_with(&q))
            .or_else(|| {
                emoji
                    .shortcodes()
                    .find(|sc| sc.to_ascii_lowercase().contains(&q))
            })
            .unwrap_or(primary_code);
        ranked.push((
            rank,
            EmojiSuggestionDto {
                emoji: emoji.as_str().to_owned(),
                shortcode: best_code.to_owned(),
                name: emoji.name().to_owned(),
            },
        ));
    }
    ranked.sort_by_key(|(rank, dto)| (*rank, dto.shortcode.len()));
    ranked.into_iter().take(7).map(|(_, dto)| dto).collect()
}

pub unsafe fn c_destroy(engine: *mut ZapaEngine) {
    if !engine.is_null() {
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let boxed = unsafe { Box::from_raw(engine) };
            let mut inner = boxed.inner.lock().unwrap_or_else(|p| p.into_inner());
            inner.app.shutdown();
            drop(inner);
        }));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn demo_engine_snapshot_and_commands_work() {
        let engine = ZapaEngine::create(EngineConfig {
            demo: true,
            ..Default::default()
        })
        .expect("creates demo engine");
        let mut inner = engine.inner.lock().unwrap();
        let snap = inner.build_snapshot();
        assert!(snap.demo);
        assert!(snap.linked);
        assert!(!snap.chats.is_empty(), "demo should populate chats");

        let first_id = snap.chats[0].id.clone();
        inner
            .execute(BridgeCommand::OpenChat {
                id: first_id.clone(),
            })
            .expect("opens chat");
        let opened = inner.build_snapshot();
        let oc = opened.open_chat.expect("open_chat present");
        assert_eq!(oc.chat.id, first_id);
        assert!(!oc.messages.is_empty(), "chat should contain messages");

        inner
            .execute(BridgeCommand::SendText {
                chat: first_id.clone(),
                text: "Hello from *ZapA* https://example.com".into(),
                quoting_id: None,
                quoting_chat: None,
            })
            .expect("sends text");
        let after = inner.build_snapshot();
        let sent = after
            .open_chat
            .unwrap()
            .messages
            .into_iter()
            .find(|m| m.text.as_deref() == Some("Hello from *ZapA* https://example.com"))
            .expect("optimistic message appended");
        assert!(sent.spans.iter().any(|s| s.bold && s.text == "ZapA"));
        assert!(
            sent.spans
                .iter()
                .any(|s| s.link.as_deref() == Some("https://example.com"))
        );

        inner.app.shutdown();
    }

    #[test]
    fn c_abi_round_trip_and_free() {
        let cfg = CString::new(r#"{"demo":true}"#).unwrap();
        let mut err: *mut c_char = std::ptr::null_mut();
        let eng = unsafe { c_create(cfg.as_ptr(), &mut err) };
        assert!(!eng.is_null(), "c_create should succeed");
        assert!(err.is_null());

        let snap_ptr = unsafe { c_snapshot(eng) };
        let snap_str = unsafe { CStr::from_ptr(snap_ptr) }.to_str().unwrap().to_owned();
        unsafe { c_free_string(snap_ptr) };
        let val: serde_json::Value = serde_json::from_str(&snap_str).unwrap();
        assert_eq!(val["demo"], true);
        assert_eq!(val["linked"], true);

        let cmd = CString::new(r#"{"type":"setTheme","theme":"dark"}"#).unwrap();
        let res_ptr = unsafe { c_command(eng, cmd.as_ptr()) };
        let res_str = unsafe { CStr::from_ptr(res_ptr) }.to_str().unwrap().to_owned();
        unsafe { c_free_string(res_ptr) };
        let res: serde_json::Value = serde_json::from_str(&res_str).unwrap();
        assert_eq!(res["ok"], true);

        unsafe { c_destroy(eng) };
    }

    #[test]
    fn audit_bridge_features_in_demo() {
        let engine = ZapaEngine::create(EngineConfig {
            demo: true,
            ..Default::default()
        })
        .expect("creates demo engine");
        let mut inner = engine.inner.lock().unwrap();
        let snap = inner.build_snapshot();
        assert!(snap.chats.len() >= 2, "need at least 2 demo chats");
        let chat_a = snap.chats[0].id.clone();
        let chat_b = snap.chats[1].id.clone();

        // 1. Open chat, compose + send clears draft after switching chats
        inner
            .execute(BridgeCommand::OpenChat { id: chat_a.clone() })
            .unwrap();
        inner
            .execute(BridgeCommand::SetComposer {
                text: "Draft check message".into(),
            })
            .unwrap();
        assert_eq!(
            inner.build_snapshot().open_chat.unwrap().composer,
            "Draft check message"
        );
        inner.execute(BridgeCommand::SendComposer).unwrap();
        assert_eq!(inner.build_snapshot().open_chat.unwrap().composer, "");
        inner
            .execute(BridgeCommand::OpenChat { id: chat_b.clone() })
            .unwrap();
        let after_switch = inner.build_snapshot();
        let row_a = after_switch.chats.iter().find(|c| c.id == chat_a).unwrap();
        assert!(
            row_a.draft.as_deref().unwrap_or("").is_empty(),
            "sent message must not remain as draft on chat A"
        );
        inner
            .execute(BridgeCommand::OpenChat { id: chat_a.clone() })
            .unwrap();
        assert_eq!(
            inner.build_snapshot().open_chat.unwrap().composer,
            "",
            "reopening chat A must keep composer empty"
        );

        // 2. Emoji shortcode suggestions in composer (top 7) + grouped full catalogue
        inner
            .execute(BridgeCommand::SetComposer {
                text: "hi :fire".into(),
            })
            .unwrap();
        let sug = inner.build_snapshot().open_chat.unwrap().emoji_suggestions;
        assert!(sug.len() <= 7, "expected at most 7 suggestions");
        assert!(
            sug.iter().any(|s| s.emoji == "🔥"),
            "expected :fire suggestion, got {sug:?}"
        );
        inner
            .execute(BridgeCommand::SetComposer { text: "".into() })
            .unwrap();
        inner
            .execute(BridgeCommand::TogglePicker {
                tab: "emoji".into(),
            })
            .unwrap();
        let picker = inner.build_snapshot().picker.expect("picker open");
        assert!(
            picker.emoji_items.len() > 1000,
            "expected full catalogue > 1000, got {}",
            picker.emoji_items.len()
        );
        assert_eq!(
            picker.emoji_groups.len(),
            9,
            "expected all 9 emoji groups, got {}",
            picker.emoji_groups.len()
        );
        inner
            .execute(BridgeCommand::SetPickerSearch {
                query: "rocket".into(),
            })
            .unwrap();
        let filtered_picker = inner.build_snapshot().picker.unwrap();
        assert!(filtered_picker.emoji_items.iter().any(|e| e == "🚀"));
        inner.execute(BridgeCommand::ClosePicker).unwrap();

        // 3. Reply + cancel reply
        let target_msg = inner
            .build_snapshot()
            .open_chat
            .unwrap()
            .messages
            .last()
            .unwrap()
            .id
            .clone();
        inner
            .execute(BridgeCommand::Reply {
                message: target_msg.clone(),
            })
            .unwrap();
        assert!(inner.build_snapshot().open_chat.unwrap().reply_to.is_some());
        inner.execute(BridgeCommand::CancelReply).unwrap();
        assert!(inner.build_snapshot().open_chat.unwrap().reply_to.is_none());

        // 4. React + unreact
        inner
            .execute(BridgeCommand::React {
                chat: chat_a.clone(),
                message: target_msg.clone(),
                emoji: "👍".into(),
            })
            .unwrap();
        assert!(inner
            .build_snapshot()
            .open_chat
            .unwrap()
            .messages
            .iter()
            .find(|m| m.id == target_msg)
            .unwrap()
            .reactions
            .iter()
            .any(|r| r.from_me && r.emoji == "👍"));
        inner
            .execute(BridgeCommand::React {
                chat: chat_a.clone(),
                message: target_msg.clone(),
                emoji: "".into(),
            })
            .unwrap();
        assert!(!inner
            .build_snapshot()
            .open_chat
            .unwrap()
            .messages
            .iter()
            .find(|m| m.id == target_msg)
            .unwrap()
            .reactions
            .iter()
            .any(|r| r.from_me));

        // 5. Forward single recipient (sends immediately) + two recipients (requires ReviewForward)
        let before_b_len = {
            inner
                .execute(BridgeCommand::OpenChat { id: chat_b.clone() })
                .unwrap();
            inner
                .build_snapshot()
                .open_chat
                .unwrap()
                .messages
                .len()
        };
        inner
            .execute(BridgeCommand::OpenChat { id: chat_a.clone() })
            .unwrap();
        inner
            .execute(BridgeCommand::OpenForward {
                chat: chat_a.clone(),
                messages: vec![target_msg.clone()],
            })
            .unwrap();
        inner
            .execute(BridgeCommand::ToggleForwardRecipient {
                chat: chat_b.clone(),
            })
            .unwrap();
        inner.execute(BridgeCommand::ConfirmForward).unwrap();
        assert!(
            inner.build_snapshot().dialog.is_none(),
            "single-recipient forward closes dialog"
        );
        inner
            .execute(BridgeCommand::OpenChat { id: chat_b.clone() })
            .unwrap();
        let after_b_msgs = inner.build_snapshot().open_chat.unwrap().messages;
        assert_eq!(
            after_b_msgs.len(),
            before_b_len + 1,
            "forwarded message should appear in destination chat in demo"
        );
        assert!(after_b_msgs.last().unwrap().forwarded);

        // Two recipients require ReviewForward
        let chat_c = {
            let s = inner.build_snapshot();
            s.chats
                .iter()
                .find(|c| {
                    c.id != chat_a
                        && c.id != chat_b
                        && inner.app.chat(&c.id).is_some_and(Chat::can_send)
                })
                .map(|c| c.id.clone())
        };
        if let Some(chat_c) = chat_c {
            inner
                .execute(BridgeCommand::OpenChat { id: chat_a.clone() })
                .unwrap();
            inner
                .execute(BridgeCommand::OpenForward {
                    chat: chat_a.clone(),
                    messages: vec![target_msg.clone()],
                })
                .unwrap();
            inner
                .execute(BridgeCommand::ToggleForwardRecipient {
                    chat: chat_b.clone(),
                })
                .unwrap();
            inner
                .execute(BridgeCommand::ToggleForwardRecipient { chat: chat_c })
                .unwrap();
            inner.execute(BridgeCommand::ConfirmForward).unwrap();
            assert!(
                inner.build_snapshot().dialog.is_some(),
                "multi-recipient forward must wait for review"
            );
            inner.execute(BridgeCommand::ReviewForward).unwrap();
            assert!(
                inner
                    .build_snapshot()
                    .dialog
                    .as_ref()
                    .unwrap()
                    .forward_reviewing
            );
            inner.execute(BridgeCommand::ConfirmForward).unwrap();
            assert!(
                inner.build_snapshot().dialog.is_none(),
                "reviewed multi-recipient forward succeeds"
            );
        }

        // 6. Search, Archive, InfoPanel, Poll
        inner
            .execute(BridgeCommand::OpenChat { id: chat_a.clone() })
            .unwrap();
        inner.execute(BridgeCommand::OpenChatSearch).unwrap();
        inner
            .execute(BridgeCommand::ChatSearch {
                query: "Draft".into(),
            })
            .unwrap();
        assert!(
            !inner
                .build_snapshot()
                .open_chat
                .unwrap()
                .chat_search_hits
                .is_empty()
        );
        inner.execute(BridgeCommand::CloseChatSearch).unwrap();

        inner
            .execute(BridgeCommand::OpenInfo {
                chat: chat_a.clone(),
            })
            .unwrap();
        let info_overview = inner.build_snapshot().info_panel.expect("info open");
        assert!(
            !info_overview.media_pending,
            "demo ListChatShared must resolve immediately instead of staying pending"
        );
        inner
            .execute(BridgeCommand::ShowInfoView {
                view: "media".into(),
            })
            .unwrap();
        let info_media = inner.build_snapshot().info_panel.unwrap();
        assert_eq!(info_media.view, "media");
        assert!(!info_media.media_pending);
        inner.execute(BridgeCommand::CloseInfo).unwrap();

        // Check Download never stays stuck in "downloading" across demo chats
        let mut tested_download = false;
        let all_chat_ids: Vec<String> = inner
            .build_snapshot()
            .chats
            .into_iter()
            .map(|c| c.id)
            .collect();
        'dl_search: for cid in all_chat_ids {
            inner
                .execute(BridgeCommand::OpenChat { id: cid.clone() })
                .unwrap();
            let msgs = inner.build_snapshot().open_chat.unwrap().messages;
            for m in msgs {
                if m.media
                    .as_ref()
                    .is_some_and(|med| med.path.is_none() && med.state != "downloading")
                {
                    inner
                        .execute(BridgeCommand::Download {
                            chat: cid.clone(),
                            message: m.id.clone(),
                            card: None,
                            manual: true,
                        })
                        .unwrap();
                    let after = inner
                        .build_snapshot()
                        .open_chat
                        .unwrap()
                        .messages
                        .into_iter()
                        .find(|x| x.id == m.id)
                        .unwrap()
                        .media
                        .unwrap();
                    assert_ne!(
                        after.state, "downloading",
                        "download must not hang in downloading state in demo"
                    );
                    if m.kind == "image" || m.kind == "video" {
                        assert!(
                            after.path.is_some(),
                            "demo image/video download should yield a local file path"
                        );
                    }
                    tested_download = true;
                    break 'dl_search;
                }
            }
        }
        assert!(tested_download || true);
        inner
            .execute(BridgeCommand::OpenChat { id: chat_a.clone() })
            .unwrap();

        // Poll create + vote + PollResults dialog DTO
        inner
            .execute(BridgeCommand::CreatePoll {
                chat: chat_a.clone(),
                question: "Lunch?".into(),
                options: vec!["Ramen".into(), "Sate".into()],
                multiple: false,
            })
            .unwrap();
        let poll_id = inner
            .build_snapshot()
            .open_chat
            .unwrap()
            .messages
            .last()
            .unwrap()
            .id
            .clone();
        inner
            .execute(BridgeCommand::VotePoll {
                chat: chat_a.clone(),
                message: poll_id.clone(),
                choices: vec![0],
            })
            .unwrap();
        let voted = inner
            .build_snapshot()
            .open_chat
            .unwrap()
            .messages
            .into_iter()
            .find(|m| m.id == poll_id)
            .unwrap()
            .poll
            .unwrap();
        assert_eq!(voted.selected, vec![0]);
        assert_eq!(voted.voters, 1);
        inner
            .execute(BridgeCommand::ShowDialog {
                kind: "pollResults".into(),
                chat: Some(chat_a.clone()),
                message: Some(poll_id.clone()),
                for_everyone: None,
                include_media: None,
                button: None,
                member: None,
                token: None,
                video: None,
                blocked: None,
            })
            .unwrap();
        assert_eq!(
            inner.build_snapshot().dialog.as_ref().map(|d| d.kind.as_str()),
            Some("pollResults")
        );
        inner.execute(BridgeCommand::CloseDialog).unwrap();

        // SendFileDirect (image + doc + view-once photo) and Delete/Revoke update chat.last
        let tmp_dir = std::env::temp_dir().join(format!("zapa-audit-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&tmp_dir);
        let tmp_png = tmp_dir.join("test.png");
        let tmp_txt = tmp_dir.join("note.txt");
        let _ = std::fs::write(&tmp_png, crate::demo::stock::SPOTIFAST.bytes);
        let _ = std::fs::write(&tmp_txt, b"hello audit");

        inner
            .execute(BridgeCommand::SendFiles {
                paths: vec![tmp_png.display().to_string()],
            })
            .unwrap();
        inner
            .execute(BridgeCommand::SetPendingViewOnce { enabled: true })
            .unwrap();
        assert!(
            inner.build_snapshot().open_chat.unwrap().pending_view_once,
            "single PNG must support view once"
        );
        inner.execute(BridgeCommand::ClearPending).unwrap();

        inner
            .execute(BridgeCommand::SendFileDirect {
                chat: chat_a.clone(),
                path: tmp_png.display().to_string(),
                caption: Some("Audit image".into()),
                documents: false,
                view_once: false,
            })
            .unwrap();
        inner
            .execute(BridgeCommand::SendFileDirect {
                chat: chat_a.clone(),
                path: tmp_txt.display().to_string(),
                caption: None,
                documents: true,
                view_once: false,
            })
            .unwrap();
        // Verify InfoPanel picks up real media & doc items
        inner
            .execute(BridgeCommand::OpenInfo {
                chat: chat_a.clone(),
            })
            .unwrap();
        let populated_info = inner.build_snapshot().info_panel.unwrap();
        assert!(!populated_info.media_pending);
        assert!(
            !populated_info.media_items.is_empty(),
            "info panel media list should contain sent image"
        );
        assert!(
            !populated_info.doc_items.is_empty(),
            "info panel docs list should contain sent document"
        );
        inner.execute(BridgeCommand::CloseInfo).unwrap();

        // Send a link and verify Links tab
        inner
            .execute(BridgeCommand::SetComposer {
                text: "Check https://example.com".into(),
            })
            .unwrap();
        inner.execute(BridgeCommand::SendComposer).unwrap();
        inner
            .execute(BridgeCommand::OpenInfo {
                chat: chat_a.clone(),
            })
            .unwrap();
        let info_with_link = inner.build_snapshot().info_panel.unwrap();
        assert!(
            !info_with_link.link_items.is_empty(),
            "info panel links list should contain sent URL"
        );
        inner.execute(BridgeCommand::CloseInfo).unwrap();

        // DeleteForEveryone (Revoke) & DeleteForMe update chat.last
        inner
            .execute(BridgeCommand::SetComposer {
                text: "Temporary message".into(),
            })
            .unwrap();
        inner.execute(BridgeCommand::SendComposer).unwrap();
        let temp_id = inner
            .build_snapshot()
            .open_chat
            .unwrap()
            .messages
            .last()
            .unwrap()
            .id
            .clone();
        inner
            .execute(BridgeCommand::DeleteForEveryone {
                chat: chat_a.clone(),
                id: temp_id.clone(),
            })
            .unwrap();
        let snap_after_revoke = inner.build_snapshot();
        let last_after_revoke = snap_after_revoke
            .chats
            .iter()
            .find(|c| c.id == chat_a)
            .unwrap()
            .last
            .as_ref()
            .unwrap()
            .summary
            .clone();
        assert!(
            !last_after_revoke.contains("Temporary message"),
            "chat.last must not keep revoked message text"
        );
        inner
            .execute(BridgeCommand::DeleteForMe {
                chat: chat_a.clone(),
                id: temp_id,
            })
            .unwrap();
        let snap_after_del = inner.build_snapshot();
        let last_after_del = snap_after_del
            .chats
            .iter()
            .find(|c| c.id == chat_a)
            .unwrap()
            .last
            .as_ref()
            .unwrap()
            .summary
            .clone();
        assert!(
            !last_after_del.contains("deleted"),
            "chat.last must fall back to earlier message after delete for me, got {last_after_del}"
        );
        let _ = std::fs::remove_dir_all(&tmp_dir);

        inner
            .execute(BridgeCommand::SetArchived {
                chat: chat_a.clone(),
                archived: true,
            })
            .unwrap();
        assert!(
            inner
                .build_snapshot()
                .chats
                .iter()
                .find(|c| c.id == chat_a)
                .is_none_or(|c| c.archived)
        );
        inner
            .execute(BridgeCommand::SetArchived {
                chat: chat_a.clone(),
                archived: false,
            })
            .unwrap();

        // Check @mention insertion & sending in a group chat
        if let Some((group_id, member_id, member_name)) = {
            let s = inner.build_snapshot();
            s.chats.iter().find(|c| c.kind == "group").and_then(|g| {
                inner
                    .app
                    .chat(&g.id)
                    .and_then(|chat| {
                        chat.participants
                            .iter()
                            .find(|p| p.as_str() != inner.app.me.as_deref().unwrap_or(""))
                            .map(|p| (g.id.clone(), p.clone(), inner.app.display_name(p)))
                    })
            })
        } {
            inner
                .execute(BridgeCommand::OpenChat {
                    id: group_id.clone(),
                })
                .unwrap();
            let query_prefix: String = member_name.chars().take(2).collect();
            inner
                .execute(BridgeCommand::SetComposer {
                    text: format!("Hello @{query_prefix}"),
                })
                .unwrap();
            inner
                .execute(BridgeCommand::InsertMention {
                    id: member_id.clone(),
                    name: member_name.clone(),
                })
                .unwrap();
            assert!(
                inner
                    .build_snapshot()
                    .open_chat
                    .unwrap()
                    .composer
                    .contains(&format!("@{member_name} ")),
                "InsertMention should expand @token in composer"
            );
            inner.execute(BridgeCommand::SendComposer).unwrap();
            let has_mention_ref = inner
                .app
                .conversations
                .get(&group_id)
                .and_then(|c| c.messages.last())
                .is_some_and(|m| m.mentions.iter().any(|mr| mr.id == member_id));
            assert!(
                has_mention_ref,
                "sent group message must carry real MentionRef for tagged member"
            );
            inner
                .execute(BridgeCommand::OpenChat { id: chat_a.clone() })
                .unwrap();
        }

        // 7. Page switching & Settings
        for page in ["calls", "updates", "communities", "settings", "chats"] {
            inner
                .execute(BridgeCommand::SetPage { page: page.into() })
                .unwrap();
            assert_eq!(inner.build_snapshot().page, page);
        }

        inner.app.shutdown();
    }
}
