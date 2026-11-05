param(
  [Parameter(Mandatory=$true)][string]$LeanFile,
  [Parameter(Mandatory=$true)][string]$Tag
)
# Measure `lake env lean <file>`: stdout/stderr/exit/elapsed/peak RSS.
# Scratch-only helper for the Delta=8 port.
$ErrorActionPreference = 'Stop'
$repo = 'C:\Users\walla\source\repos\Rule30PrizeKit-private'
$dir = Split-Path -Parent $LeanFile
$stdout = Join-Path $dir "$Tag.stdout.log"
$stderr = Join-Path $dir "$Tag.stderr.log"
$meta = Join-Path $dir "$Tag.meta.txt"

$sw = [System.Diagnostics.Stopwatch]::StartNew()
$proc = Start-Process -FilePath 'lake' -ArgumentList @('env','lean',$LeanFile) `
  -WorkingDirectory $repo -NoNewWindow -PassThru `
  -RedirectStandardOutput $stdout -RedirectStandardError $stderr
$peak = 0L
while (-not $proc.HasExited) {
  Start-Sleep -Milliseconds 200
  try {
    $p = Get-Process -Id $proc.Id -ErrorAction Stop
    if ($p.PeakWorkingSet64 -gt $peak) { $peak = $p.PeakWorkingSet64 }
    # lake spawns the real lean child; track children too
    Get-CimInstance Win32_Process -Filter "ParentProcessId=$($proc.Id)" -ErrorAction SilentlyContinue |
      ForEach-Object {
        try {
          $cp = Get-Process -Id $_.ProcessId -ErrorAction Stop
          if ($cp.PeakWorkingSet64 -gt $peak) { $peak = $cp.PeakWorkingSet64 }
        } catch {}
      }
  } catch { break }
}
$sw.Stop()
$exit = $proc.ExitCode
@(
  "EXIT=$exit"
  ("ELAPSED_SEC={0:N1}" -f $sw.Elapsed.TotalSeconds)
  ("PEAK_RSS_MB={0:N1}" -f ($peak / 1MB))
  "FILE=$LeanFile"
) | Set-Content -Path $meta -Encoding utf8
Get-Content $meta
