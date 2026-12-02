# AXIOM Gate zero-compile installer for Windows PowerShell.
# Usage:
#   irm https://github.com/Impius-Lab/axiom-gate/releases/download/v0.1.1/install.ps1 | iex
# Optional env overrides:
#   $env:AXIOM_GATE_VERSION = "v0.1.1"  (or "latest")
#   $env:AXIOM_GATE_INSTALL_DIR = "$env:LOCALAPPDATA\axiom-gate\bin"
#   $env:AXIOM_GATE_REPO = "Impius-Lab/axiom-gate"

$ErrorActionPreference = "Stop"
$TlsProtocols = [Net.SecurityProtocolType]::Tls12
if ([Enum]::GetNames([Net.SecurityProtocolType]) -contains "Tls13") {
    $TlsProtocols = $TlsProtocols -bor [Net.SecurityProtocolType]::Tls13
}
[Net.ServicePointManager]::SecurityProtocol = $TlsProtocols

Add-Type -AssemblyName System.Net.Http
Add-Type -AssemblyName System.IO.Compression.FileSystem

$PinnedRepo = "Impius-Lab/axiom-gate"
$PinnedVersion = "v0.1.1"
$PinnedWinSha256ByVersion = @{
    "v0.1.1" = "5f583ef38ee0e22275f8efa14289bdbf75270512479df9e17177ce56f91049e5"
    "v0.1.0" = "c667b076330635ec8eef5d4c020df6d8e00aa314c7fdfb76c287fdf4f8ecb3c5"
}

$Repo = if ($env:AXIOM_GATE_REPO) { $env:AXIOM_GATE_REPO.Trim() } else { $PinnedRepo }
$Version = if ($env:AXIOM_GATE_VERSION) { $env:AXIOM_GATE_VERSION.Trim() } else { $PinnedVersion }
$InstallDir = if ($env:AXIOM_GATE_INSTALL_DIR) {
    $env:AXIOM_GATE_INSTALL_DIR.Trim()
} else {
    Join-Path $env:LOCALAPPDATA "axiom-gate\bin"
}

if ($Repo -notmatch '^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$' -or $Repo.Contains('..')) {
    throw "[axiom-gate] Invalid AXIOM_GATE_REPO '$Repo'."
}
if ($Version -notmatch '^(latest|v[0-9]+\.[0-9]+\.[0-9]+([-.][A-Za-z0-9.]+)?)$' -or $Version.Contains('..')) {
    throw "[axiom-gate] Invalid AXIOM_GATE_VERSION '$Version'."
}

function Invoke-HttpsDownload {
    param(
        [Parameter(Mandatory = $true)][string]$Uri,
        [Parameter(Mandatory = $true)][string]$OutFile,
        [int]$MaxRedirects = 5
    )

    $CurrentUri = [Uri]$Uri
    if ($CurrentUri.Scheme -ne "https") {
        throw "[axiom-gate] Refusing non-HTTPS download URL: $Uri"
    }

    $Handler = New-Object System.Net.Http.HttpClientHandler
    $Handler.AllowAutoRedirect = $false
    $Client = New-Object System.Net.Http.HttpClient($Handler)
    $Client.Timeout = [TimeSpan]::FromSeconds(120)
    $Client.DefaultRequestHeaders.UserAgent.ParseAdd("axiom-gate-installer/0.1.1")

    try {
        for ($Hop = 0; $Hop -le $MaxRedirects; $Hop++) {
            $Resp = $Client.GetAsync($CurrentUri, [System.Net.Http.HttpCompletionOption]::ResponseHeadersRead).GetAwaiter().GetResult()
            try {
                $Code = [int]$Resp.StatusCode
                if ($Code -ge 300 -and $Code -lt 400) {
                    $Loc = $Resp.Headers.Location
                    if ($null -eq $Loc) {
                        throw "[axiom-gate] Redirect HTTP $Code without Location header from $CurrentUri"
                    }
                    $NextUri = if ($Loc.IsAbsoluteUri) { $Loc } else { New-Object Uri($CurrentUri, $Loc) }
                    if ($NextUri.Scheme -ne "https") {
                        throw "[axiom-gate] Refusing non-HTTPS redirect from $CurrentUri to $NextUri"
                    }
                    if ($Hop -eq $MaxRedirects) {
                        throw "[axiom-gate] Exceeded maximum HTTPS redirects ($MaxRedirects)"
                    }
                    $CurrentUri = $NextUri
                    continue
                }
                if (-not $Resp.IsSuccessStatusCode) {
                    throw "[axiom-gate] Download failed for $CurrentUri (HTTP $Code)"
                }
                $InStream = $Resp.Content.ReadAsStreamAsync().GetAwaiter().GetResult()
                $OutStream = [System.IO.File]::Open($OutFile, [System.IO.FileMode]::Create, [System.IO.FileAccess]::Write, [System.IO.FileShare]::None)
                try {
                    $InStream.CopyTo($OutStream)
                    $OutStream.Flush()
                } finally {
                    $OutStream.Dispose()
                    $InStream.Dispose()
                }
                return
            } finally {
                $Resp.Dispose()
            }
        }
    } finally {
        $Client.Dispose()
        $Handler.Dispose()
    }
}

$Archive = "axiom-gate-windows-x86_64.zip"
$BaseUrl = if ($Version -eq "latest") {
    "https://github.com/$Repo/releases/latest/download"
} else {
    "https://github.com/$Repo/releases/download/$Version"
}

$TmpDir = Join-Path ([IO.Path]::GetTempPath()) ("axiom-gate-install-" + [Guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Force -Path $TmpDir | Out-Null
$TmpDest = $null

try {
    $ArchivePath = Join-Path $TmpDir $Archive
    $SumsPath = Join-Path $TmpDir "SHA256SUMS.txt"

    $ExpectedSha = if ($Repo -eq $PinnedRepo -and $PinnedWinSha256ByVersion.ContainsKey($Version)) {
        $PinnedWinSha256ByVersion[$Version]
    } else {
        $null
    }

    Write-Host "[axiom-gate] Downloading $Archive from $BaseUrl..."
    Invoke-HttpsDownload -Uri "$BaseUrl/$Archive" -OutFile $ArchivePath

    if (-not $ExpectedSha) {
        Invoke-HttpsDownload -Uri "$BaseUrl/SHA256SUMS.txt" -OutFile $SumsPath
        foreach ($Line in (Get-Content -LiteralPath $SumsPath -Encoding UTF8)) {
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
    }

    $ActualSha = (Get-FileHash -LiteralPath $ArchivePath -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($ActualSha -ne $ExpectedSha) {
        throw "[axiom-gate] SHA-256 verification FAILED for $Archive! expected=$ExpectedSha actual=$ActualSha"
    }
    Write-Host "[axiom-gate] SHA-256 verified: $ActualSha"

    $ExtractDir = Join-Path $TmpDir "extract"
    New-Item -ItemType Directory -Force -Path $ExtractDir | Out-Null
    $SrcBin = Join-Path $ExtractDir "axiom-gate.exe"

    $Zip = [System.IO.Compression.ZipFile]::OpenRead($ArchivePath)
    try {
        $TargetEntry = $null
        foreach ($Entry in $Zip.Entries) {
            $Norm = $Entry.FullName -replace '\\', '/'
            if ($Norm.StartsWith('/') -or $Norm.Contains('..') -or $Norm.Contains(':')) {
                throw "[axiom-gate] Unsafe zip entry '$Norm'; refusing to extract."
            }
            if (($Norm -replace '^\./', '') -eq 'axiom-gate.exe') {
                $TargetEntry = $Entry
            }
        }
        if ($null -eq $TargetEntry) {
            throw "[axiom-gate] Archive did not contain axiom-gate.exe."
        }
        [System.IO.Compression.ZipFileExtensions]::ExtractToFile($TargetEntry, $SrcBin, $true)
    } finally {
        $Zip.Dispose()
    }

    if (-not (Test-Path -LiteralPath $SrcBin -PathType Leaf)) {
        throw "[axiom-gate] Extracted archive did not contain axiom-gate.exe."
    }

    New-Item -ItemType Directory -Force -Path $InstallDir | Out-Null
    $DestBin = Join-Path $InstallDir "axiom-gate.exe"
    $TmpDest = Join-Path $InstallDir (".axiom-gate.exe.tmp-" + [Guid]::NewGuid().ToString("N"))
    Copy-Item -LiteralPath $SrcBin -Destination $TmpDest -Force
    Move-Item -LiteralPath $TmpDest -Destination $DestBin -Force
    $TmpDest = $null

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
    if ($TmpDest -and (Test-Path -LiteralPath $TmpDest)) {
        Remove-Item -LiteralPath $TmpDest -Force -ErrorAction SilentlyContinue
    }
    if (Test-Path -LiteralPath $TmpDir) {
        Remove-Item -LiteralPath $TmpDir -Recurse -Force -ErrorAction SilentlyContinue
    }
}
