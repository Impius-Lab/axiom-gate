import type { ToastNotice } from "../types/studio";

interface ToastLaneProps {
  toasts: ToastNotice[];
  onDismiss: (id: number) => void;
}

export function ToastLane({ toasts, onDismiss }: ToastLaneProps) {
  if (toasts.length === 0) return null;

  return (
    <div className="toast-lane" role="region" aria-label="Studio notifications" aria-live="polite">
      {toasts.map((toast) => (
        <div
          key={toast.id}
          className={`toast-card ${
            toast.tone === "stamp"
              ? "toast-card--stamp"
              : toast.tone === "amber"
                ? "toast-card--amber"
                : ""
          }`}
        >
          <div>
            <p className="toast-title">{toast.title}</p>
            {toast.detail && <p className="toast-detail">{toast.detail}</p>}
          </div>
          <button
            type="button"
            className="btn btn--ghost btn--sm"
            onClick={() => onDismiss(toast.id)}
            aria-label={`Dismiss notification: ${toast.title}`}
          >
            x
          </button>
        </div>
      ))}
    </div>
  );
}
