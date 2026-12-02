# AXIOM Gate zero-compile installer for Windows PowerShell.
# Usage:
#   irm https://github.com/Impius-Lab/axiom-gate/releases/latest/download/install.ps1 | iex
# Optional env overrides:
#   $env:AXIOM_GATE_VERSION = "v0.1.0"
#   $env:AXIOM_GATE_INSTALL_DIR = "$env:LOCALAPPDATA\axiom-gate\bin"
#   $env:AXIOM_GATE_REPO = "Impius-Lab/axiom-gate"

$ErrorActionPreference = "Stop"
[Net.ServicePointManager]::SecurityProtocol = [Net.SecurityProtocolType]::Tls12

$Repo = if ($env:AXIOM_GATE_REPO) { $env:AXIOM_GATE_REPO } else { "Impius-Lab/axiom-gate" }
$Version = if ($env:AXIOM_GATE_VERSION) { $env:AXIOM_GATE_VERSION } else { "latest" }
$InstallDir = if ($env:AXIOM_GATE_INSTALL_DIR) {
    $env:AXIOM_GATE_INSTALL_DIR
} else {
    Join-Path $env:LOCALAPPDATA "axiom-gate\bin"
}

$Archive = "axiom-gate-windows-x86_64.zip"
$BaseUrl = if ($Version -eq "latest") {
    "https://github.com/$Repo/releases/latest/download"
} else {
    "https://github.com/$Repo/releases/download/$Version"
}

$TmpDir = Join-Path ([IO.Path]::GetTempPath()) ("axiom-gate-install-" + [Guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Force -Path $TmpDir | Out-Null

try {
    $ArchivePath = Join-Path $TmpDir $Archive
    $SumsPath = Join-Path $TmpDir "SHA256SUMS.txt"

    Write-Host "[axiom-gate] Downloading $Archive from $BaseUrl..."
    Invoke-WebRequest -UseBasicParsing -Uri "$BaseUrl/$Archive" -OutFile $ArchivePath
    Invoke-WebRequest -UseBasicParsing -Uri "$BaseUrl/SHA256SUMS.txt" -OutFile $SumsPath

    $ExpectedSha = $null
    foreach ($Line in (Get-Content -Path $SumsPath -Encoding UTF8)) {
        if ($Line -match '^\s*([0-9a-fA-F]{64})\s+\*?(.+?)\s*$') {
            if ($Matches[2] -eq $Archive) {
                $ExpectedSha = $Matches[1].ToLowerInvariant()
                break
            }
        }
    }

    if (-not $ExpectedSha) {
        throw "[axiom-gate] $Archive not found in SHA256SUMS.txt; refusing to install."
    }

    $ActualSha = (Get-FileHash -Path $ArchivePath -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($ActualSha -ne $ExpectedSha) {
        throw "[axiom-gate] SHA-256 verification FAILED for $Archive! expected=$ExpectedSha actual=$ActualSha"
    }
    Write-Host "[axiom-gate] SHA-256 verified: $ActualSha"

    $ExtractDir = Join-Path $TmpDir "extract"
    Expand-Archive -Path $ArchivePath -DestinationPath $ExtractDir -Force

    $SrcBin = Join-Path $ExtractDir "axiom-gate.exe"
    if (-not (Test-Path -LiteralPath $SrcBin -PathType Leaf)) {
        throw "[axiom-gate] Extracted archive did not contain axiom-gate.exe."
    }

    New-Item -ItemType Directory -Force -Path $InstallDir | Out-Null
    $DestBin = Join-Path $InstallDir "axiom-gate.exe"
    Copy-Item -LiteralPath $SrcBin -Destination $DestBin -Force

    $UserPath = [Environment]::GetEnvironmentVariable("Path", "User")
    $Parts = @()
    if ($UserPath) {
        $Parts = $UserPath -split ';' | Where-Object { $_ -and $_.Trim() -ne "" }
    }
    $AlreadyInUserPath = $false
    foreach ($P in $Parts) {
        if ($P.TrimEnd('\') -ieq $InstallDir.TrimEnd('\')) {
            $AlreadyInUserPath = $true
            break
        }
    }
    if (-not $AlreadyInUserPath) {
        $NewUserPath = (@($Parts) + $InstallDir) -join ';'
        [Environment]::SetEnvironmentVariable("Path", $NewUserPath, "User")
        Write-Host "[axiom-gate] Added $InstallDir to your User PATH (restart terminal to pick up globally)."
    }

    if (-not ($env:PATH -split ';' | Where-Object { $_.TrimEnd('\') -ieq $InstallDir.TrimEnd('\') })) {
        $env:PATH = "$InstallDir;$env:PATH"
    }

    Write-Host "[axiom-gate] Installed to $DestBin"
    & $DestBin --version
} finally {
    if (Test-Path -LiteralPath $TmpDir) {
        Remove-Item -LiteralPath $TmpDir -Recurse -Force -ErrorAction SilentlyContinue
    }
}
