$ErrorActionPreference = 'Stop'
$sw = [System.Diagnostics.Stopwatch]::StartNew()
$p = Start-Process -FilePath "lake" -ArgumentList @("env","lean","scratch/delta7_lean_port_handoff_20261028_v1/Delta7PortScratch.lean") -NoNewWindow -PassThru -RedirectStandardOutput "scratch/delta7_lean_port_handoff_20261028_v1/compile5.stdout.log" -RedirectStandardError "scratch/delta7_lean_port_handoff_20261028_v1/compile5.stderr.log"
$peak = 0
while (-not $p.HasExited) {
  Start-Sleep -Milliseconds 500
  $p.Refresh()
  # sum peak working set of lake + child lean processes
  $sum = 0
  Get-Process | Where-Object { $_.ProcessName -match '^(lean|lake)' } | ForEach-Object { $sum += $_.PeakWorkingSet64 }
  if ($sum -gt $peak) { $peak = $sum }
}
$sw.Stop()
"EXIT=$($p.ExitCode) ELAPSED=$([math]::Round($sw.Elapsed.TotalSeconds,1))s PEAK_RSS_MB=$([math]::Round($peak/1MB,1))" | Tee-Object "scratch/delta7_lean_port_handoff_20261028_v1/compile5.meta.txt"
