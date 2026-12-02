#![forbid(unsafe_code)]

//! Standalone binary entrypoint for `axiom-gate` (`crates/axiom-gate-cli`).
//!
//! Supports both direct ergonomic invocation (`axiom-gate <subcommand> ...`) and
//! legacy umbrella invocation (`axiom-gate gate <subcommand> ...`) for 100%
//! backward compatibility with existing SDKs and scripts.

use std::ffi::OsString;

use axiom_gate_cli::{run_gate_command, GateArgs, GateSubcommand};
use clap::Parser;

#[derive(Parser, Debug)]
#[command(
    name = "axiom-gate",
    version = env!("CARGO_PKG_VERSION"),
    about = "AXIOM Gate — Proof-Carrying AI Agent Tool Firewall (6 fail-closed locks, frozen <2,000 LoC TCB, MCP server)"
)]
struct StandaloneCli {
    #[command(subcommand)]
    command: GateSubcommand,
}

/// Strips a redundant leading `gate` token (`axiom-gate gate <subcommand> ...`)
/// so both direct and legacy `[bin, "gate", ...]` invocations work identically.
fn normalize_cli_args<I, T>(raw_args: I) -> Vec<OsString>
where
    I: IntoIterator<Item = T>,
    T: Into<OsString>,
{
    let mut args: Vec<OsString> = raw_args.into_iter().map(Into::into).collect();
    if args.len() >= 2 && args[1] == "gate" {
        args.remove(1);
    }
    args
}

fn parse_standalone_args<I, T>(raw_args: I) -> Result<StandaloneCli, clap::Error>
where
    I: IntoIterator<Item = T>,
    T: Into<OsString>,
{
    let normalized = normalize_cli_args(raw_args);
    StandaloneCli::try_parse_from(normalized)
}

fn main() {
    std::thread::Builder::new()
        .name("axiom-gate-main".to_string())
        .stack_size(64 * 1024 * 1024)
        .spawn(cli_main)
        .expect("Failed to spawn 64 MiB axiom-gate worker thread")
        .join()
        .expect("axiom-gate worker thread panicked");
}

fn cli_main() {
    let cli = match parse_standalone_args(std::env::args_os()) {
        Ok(parsed) => parsed,
        Err(err) => err.exit(),
    };

    if run_gate_command(GateArgs {
        command: cli.command,
    })
    .is_err()
    {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::error::ErrorKind;

    #[test]
    fn test_direct_and_legacy_gate_subcommand_parsing() {
        let direct = parse_standalone_args(["axiom-gate", "arena", "--json"])
            .expect("direct axiom-gate arena --json");
        assert!(matches!(
            direct.command,
            GateSubcommand::Arena { json: true, .. }
        ));

        let legacy = parse_standalone_args(["axiom-gate", "gate", "arena", "--json"])
            .expect("legacy axiom-gate gate arena --json");
        assert!(matches!(
            legacy.command,
            GateSubcommand::Arena { json: true, .. }
        ));

        let legacy_mcp = parse_standalone_args([
            "axiom-gate",
            "gate",
            "mcp-serve",
            "--policy-dir",
            "./policies",
            "--transport",
            "stdio",
        ])
        .expect("legacy axiom-gate gate mcp-serve");
        assert!(matches!(legacy_mcp.command, GateSubcommand::McpServe { .. }));
    }

    #[test]
    fn test_version_flag_outputs_axiom_gate_version() {
        let err = parse_standalone_args(["axiom-gate", "--version"]).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::DisplayVersion);
        assert_eq!(
            err.to_string().trim(),
            format!("axiom-gate {}", env!("CARGO_PKG_VERSION"))
        );
        assert_eq!(err.to_string().trim(), "axiom-gate 0.1.1");
    }
}
