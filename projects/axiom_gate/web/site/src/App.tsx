import { useEffect, useRef, useState } from "react";
import { AttackPlayground } from "./components/AttackPlayground";
import { LegalPages, type LegalPageId } from "./components/LegalPages";
import { LicensingSection } from "./components/LicensingSection";
import { MemoryBoundaryVisualizer } from "./components/MemoryBoundaryVisualizer";
import { QuickstartPanel } from "./components/QuickstartPanel";
import { SecurityMatrix } from "./components/SecurityMatrix";
import { SixLockSchematic } from "./components/SixLockSchematic";
import { ToolPacksCatalog } from "./components/ToolPacksCatalog";

type RouteTab =
  | "home"
  | "playground"
  | "packs"
  | "quickstart"
  | "licensing"
  | LegalPageId;

const NAV_ITEMS: Array<{ id: Exclude<RouteTab, LegalPageId>; label: string }> = [
  { id: "home", label: "Overview" },
  { id: "playground", label: "Red-Team Workbench" },
  { id: "packs", label: "7 Verified Tools" },
  { id: "quickstart", label: "Quickstart" },
  { id: "licensing", label: "Pricing & License" },
];

function isLegalTab(tab: RouteTab): tab is LegalPageId {
  return tab === "terms" || tab === "privacy" || tab === "refunds";
}

function parseLocationToTab(pathname: string, hash: string): RouteTab {
  const cleanPath = pathname.replace(/\/+$/, "").toLowerCase();
  if (cleanPath === "/terms") return "terms";
  if (cleanPath === "/privacy") return "privacy";
  if (cleanPath === "/refunds") return "refunds";

  const cleanHash = hash.replace(/^#\/?/, "").toLowerCase();
  if (cleanHash === "terms") return "terms";
  if (cleanHash === "privacy") return "privacy";
  if (cleanHash === "refunds") return "refunds";
  if (cleanHash === "playground") return "playground";
  if (cleanHash === "packs") return "packs";
  if (cleanHash === "quickstart") return "quickstart";
  if (cleanHash === "licensing") return "licensing";
  return "home";
}

export function App() {
  const [activeTab, setActiveTab] = useState<RouteTab>(() =>
    parseLocationToTab(window.location.pathname, window.location.hash),
  );
  const [scrolled, setScrolled] = useState<boolean>(false);
  const [mobileMenuOpen, setMobileMenuOpen] = useState<boolean>(false);
  const [workbenchPreset, setWorkbenchPreset] = useState<string | null>(null);
  const [workbenchNonce, setWorkbenchNonce] = useState<number>(0);

  const heroStageRef = useRef<HTMLDivElement | null>(null);
  const pointerRafRef = useRef<number | null>(null);
  const pendingPointerRef = useRef<{ x: number; y: number } | null>(null);

  useEffect(() => {
    const syncFromLocation = () => {
      setActiveTab(
        parseLocationToTab(window.location.pathname, window.location.hash),
      );
    };
    const onScroll = () => {
      setScrolled(window.scrollY > 16);
    };
    window.addEventListener("popstate", syncFromLocation);
    window.addEventListener("hashchange", syncFromLocation);
    window.addEventListener("scroll", onScroll, { passive: true });
    onScroll();
    return () => {
      window.removeEventListener("popstate", syncFromLocation);
      window.removeEventListener("hashchange", syncFromLocation);
      window.removeEventListener("scroll", onScroll);
    };
  }, []);

  useEffect(() => {
    const titleMap: Record<LegalPageId, string> = {
      terms: "Terms of Service: AXIOM Gate",
      privacy: "Privacy Policy: AXIOM Gate",
      refunds: "Refund Policy: AXIOM Gate",
    };
    document.title = isLegalTab(activeTab)
      ? titleMap[activeTab]
      : "AXIOM Gate: Proof-Carrying AI Agent Tool Firewall";
  }, [activeTab]);

  // Smooth non-blocking IntersectionObserver reveals (only hides sections strictly below fold)
  useEffect(() => {
    const targets = Array.from(
      document.querySelectorAll<HTMLElement>(".reveal-section"),
    );
    if (targets.length === 0) return;

    const prefersReduced =
      typeof window.matchMedia === "function" &&
      window.matchMedia("(prefers-reduced-motion: reduce)").matches;

    if (prefersReduced || typeof IntersectionObserver === "undefined") {
      targets.forEach((el) => {
        el.classList.remove("reveal-pending");
        el.classList.add("is-visible");
      });
      return;
    }

    const observer = new IntersectionObserver(
      (entries) => {
        for (const entry of entries) {
          if (entry.isIntersecting) {
            entry.target.classList.remove("reveal-pending");
            entry.target.classList.add("is-visible");
            observer.unobserve(entry.target);
          }
        }
      },
      { threshold: 0.04, rootMargin: "0px 0px -20px 0px" },
    );

    targets.forEach((el) => {
      const rect = el.getBoundingClientRect();
      if (rect.top < window.innerHeight * 0.98) {
        el.classList.remove("reveal-pending");
        el.classList.add("is-visible");
      } else {
        el.classList.add("reveal-pending");
        observer.observe(el);
      }
    });

    return () => observer.disconnect();
  }, [activeTab]);

  function handleHeroPointerMove(e: React.PointerEvent<HTMLDivElement>) {
    const el = heroStageRef.current;
    if (!el) return;
    const rect = el.getBoundingClientRect();
    pendingPointerRef.current = {
      x: Math.round(e.clientX - rect.left),
      y: Math.round(e.clientY - rect.top),
    };
    if (pointerRafRef.current === null) {
      pointerRafRef.current = requestAnimationFrame(() => {
        pointerRafRef.current = null;
        const pt = pendingPointerRef.current;
        if (pt && heroStageRef.current) {
          heroStageRef.current.style.setProperty("--mx", `${pt.x}px`);
          heroStageRef.current.style.setProperty("--my", `${pt.y}px`);
        }
      });
    }
  }

  function navigateTo(tab: RouteTab) {
    setActiveTab(tab);
    setMobileMenuOpen(false);
    const nextUrl = isLegalTab(tab)
      ? `/${tab}`
      : tab === "home"
        ? "/"
        : `/#${tab}`;
    const currentUrl = `${window.location.pathname}${window.location.hash}`;
    if (currentUrl !== nextUrl) {
      window.history.pushState(null, "", nextUrl);
    }
    window.scrollTo({ top: 0, behavior: "auto" });
  }

  function handleAttackToolFromCatalog(presetId: string) {
    setWorkbenchPreset(presetId);
    setWorkbenchNonce((n) => n + 1);
    if (activeTab === "home") {
      const target = document.getElementById("playground");
      if (target) {
        target.scrollIntoView({ behavior: "smooth" });
      }
    } else {
      navigateTo("playground");
    }
  }

  function handleLegalLinkClick(
    e: React.MouseEvent<HTMLAnchorElement>,
    page: LegalPageId,
  ) {
    if (
      !e.metaKey &&
      !e.ctrlKey &&
      !e.shiftKey &&
      !e.altKey &&
      e.button === 0
    ) {
      e.preventDefault();
      navigateTo(page);
    }
  }

  const isLightOnlyView =
    isLegalTab(activeTab) ||
    activeTab === "quickstart" ||
    activeTab === "licensing";

  return (
    <div className="site-root">
      <header
        className={`site-header${scrolled ? " is-scrolled" : ""}${
          isLightOnlyView ? " is-light-route" : ""
        }`}
      >
        <div className="header-inner">
          <button
            type="button"
            className="brand-button"
            onClick={() => navigateTo("home")}
          >
            <svg
              className="brand-mark"
              width="22"
              height="22"
              viewBox="0 0 24 24"
              aria-hidden="true"
            >
              <rect
                x="2"
                y="2"
                width="20"
                height="20"
                rx="2"
                fill="none"
                stroke="currentColor"
                strokeWidth="2"
              />
              <path
                d="M7.5 12.2 L10.6 15.3 L16.8 8.8"
                fill="none"
                stroke="#00d084"
                strokeWidth="2.4"
              />
            </svg>
            <span className="brand-wordmark">AXIOM Gate</span>
            <span className="brand-edition mono">v0.1.1</span>
          </button>

          <button
            type="button"
            className="mobile-nav-toggle mono"
            aria-expanded={mobileMenuOpen}
            aria-controls="primary-nav"
            onClick={() => setMobileMenuOpen((open) => !open)}
          >
            {mobileMenuOpen ? "Close" : "Menu"}
          </button>

          <nav
            id="primary-nav"
            className={`primary-nav${mobileMenuOpen ? " is-open" : ""}`}
            aria-label="Primary navigation"
          >
            {NAV_ITEMS.map((item) => (
              <button
                key={item.id}
                type="button"
                className="nav-tab"
                aria-current={activeTab === item.id ? "page" : undefined}
                onClick={() => {
                  setMobileMenuOpen(false);
                  if (activeTab === "home" && item.id !== "home") {
                    const anchor = document.getElementById(item.id);
                    if (anchor) {
                      anchor.scrollIntoView({ behavior: "smooth" });
                      return;
                    }
                  }
                  navigateTo(item.id);
                }}
              >
                {item.label}
              </button>
            ))}
          </nav>
        </div>
      </header>

      <main>
        {isLegalTab(activeTab) ? (
          <div className="band-chalk band-chalk--solo">
            <div className="band-inner">
              <LegalPages
                page={activeTab}
                onNavigateLegal={(legalPage) => navigateTo(legalPage)}
                onBackHome={() => navigateTo("home")}
              />
            </div>
          </div>
        ) : activeTab === "home" ? (
          <>
            {/* DARK PRECISION LAB BAND: Hero + Living 6-Lock Interlock + Memory X-Ray + Workbench + 7-Tool Rack */}
            <div
              ref={heroStageRef}
              className="band-obsidian"
              onPointerMove={handleHeroPointerMove}
            >
              <div className="band-inner">
                <section className="hero-stage">
                  <div className="hero-copy-block">
                    <h1 className="hero-headline">
                      Stop prompt injection before it hits your APIs.
                    </h1>
                    <p className="hero-subcopy">
                      Every AI tool runs in a fuel-metered Wasm jail verified by
                      a 1,764-line proof checker, keeping keys strictly on host.
                    </p>
                    <div className="hero-cta-row">
                      <button
                        type="button"
                        className="btn-hsm-primary btn-hsm-hero"
                        onClick={() => {
                          const el = document.getElementById("playground");
                          if (el) {
                            el.scrollIntoView({ behavior: "smooth" });
                          } else {
                            navigateTo("playground");
                          }
                        }}
                      >
                        Explore Interactive Simulator
                      </button>
                    </div>
                  </div>

                  <SixLockSchematic interactiveScenarios />
                </section>

                <MemoryBoundaryVisualizer />
                <AttackPlayground
                  externalPresetId={workbenchPreset}
                  externalTriggerNonce={workbenchNonce}
                />
                <ToolPacksCatalog onAttackTool={handleAttackToolFromCatalog} />
              </div>
            </div>

            {/* ARCHITECTURAL CHALK EDITORIAL BAND: Matrix + Non-Goals + Quickstart + Pricing & Claim */}
            <div className="band-chalk">
              <div className="band-inner">
                <SecurityMatrix />
                <QuickstartPanel />
                <LicensingSection />
              </div>
            </div>
          </>
        ) : activeTab === "playground" || activeTab === "packs" ? (
          <div className="band-obsidian band-obsidian--solo">
            <div className="band-inner">
              <div className="focused-banner focused-banner--dark">
                <button
                  type="button"
                  className="btn-hsm-secondary"
                  onClick={() => navigateTo("home")}
                >
                  &larr; Back to full overview
                </button>
                <span className="mono focused-breadcrumb">
                  AXIOM Gate /{" "}
                  {NAV_ITEMS.find((n) => n.id === activeTab)?.label}
                </span>
              </div>

              {activeTab === "playground" && (
                <AttackPlayground
                  externalPresetId={workbenchPreset}
                  externalTriggerNonce={workbenchNonce}
                />
              )}
              {activeTab === "packs" && (
                <ToolPacksCatalog onAttackTool={handleAttackToolFromCatalog} />
              )}
            </div>
          </div>
        ) : (
          <div className="band-chalk band-chalk--solo">
            <div className="band-inner">
              <div className="focused-banner focused-banner--light">
                <button
                  type="button"
                  className="btn-chalk-secondary"
                  onClick={() => navigateTo("home")}
                >
                  &larr; Back to full overview
                </button>
                <span className="mono focused-breadcrumb">
                  AXIOM Gate /{" "}
                  {NAV_ITEMS.find((n) => n.id === activeTab)?.label}
                </span>
              </div>

              {activeTab === "quickstart" && <QuickstartPanel />}
              {activeTab === "licensing" && <LicensingSection />}
            </div>
          </div>
        )}
      </main>

      <footer className="site-footer">
        <div className="footer-inner">
          <p className="footer-colophon">
            <strong>AXIOM Gate v0.1.1</strong> by Impius-Lab. Proof-Carrying
            AI Agent Tool Firewall backed by frozen <code>axiom-tcb</code>{" "}
            (1,764 code LoC, 0 unsafe in workspace, 0 solver/compiler deps).
            Open-Core: MIT / Apache-2.0 Core (Permanent) + Source-Available
            Commercial Pro Packs.
          </p>
          <nav
            className="footer-links mono"
            aria-label="Legal and security links"
          >
            <a
              href="/terms"
              onClick={(e) => handleLegalLinkClick(e, "terms")}
            >
              Terms
            </a>
            <a
              href="/privacy"
              onClick={(e) => handleLegalLinkClick(e, "privacy")}
            >
              Privacy
            </a>
            <a
              href="/refunds"
              onClick={(e) => handleLegalLinkClick(e, "refunds")}
            >
              Refunds
            </a>
            <a
              href="https://github.com/Impius-Lab/axiom-gate/blob/main/SECURITY.md"
              target="_blank"
              rel="noopener noreferrer"
            >
              Security Policy
            </a>
            <a href="/.well-known/security.txt">security.txt</a>
          </nav>
        </div>
      </footer>
    </div>
  );
}

export default App;
