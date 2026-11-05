# probe_correlation_scan.ps1 — reproducible correlation scan over the pool refinement
#
# PURPOSE
#   Given the three observables pinned in AUDIT.md §A8, scan a (t0, P, K) grid and report whether
#   DeficitS (= U - survivor) or DeficitU (= U - max of last pair) tracks K, P, or the split count.
#
# WHY A SCRIPT AND NOT A ONE-LINER
#   EC-SIM-CASE (see EC_LEDGER.md): PowerShell variable names are CASE-INSENSITIVE. $T/$t, $W/$w and
#   $U/$u are each ONE variable. Three silent bugs came from this in a single session; two produced
#   false results, one of them a false 14/14 FAIL against a correct table. This file uses distinct
#   names only, and asserts a calibration value that the Lean module PROVES before reporting.
#
# CALIBRATION (aborts if it fails)
#   cell(14, -3) must be True — module: cell_thirteenth_left_subdiag_closed_form_of_ge_three at t = 3.
#
# OUTPUTS
#   correlation_scan_results.csv  — one row per configuration, full record
#   stdout                        — grouped summaries only (never the raw 324 rows)
#
# USAGE
#   powershell -File probe_correlation_scan.ps1
#   powershell -File probe_correlation_scan.ps1 -Cone 220 -Rows 200 -MaxW 60

param(
  [int]$Cone = 200,
  [int]$Rows = 188,
  [int]$MaxW = 40
)

$GW = 2 * $Cone + 1
$grid = New-Object 'bool[]' (($Rows + 1) * $GW)
$grid[$Cone] = $true

for ($tt = 0; $tt -lt $Rows; $tt++) {
  $base = $tt * $GW
  $nbase = ($tt + 1) * $GW
  for ($ix = 0; $ix -lt $GW; $ix++) {
    $lv = 0; if (($ix - 1) -ge 0) { if ($grid[$base + $ix - 1]) { $lv = 1 } }
    $cv = 0; if ($grid[$base + $ix]) { $cv = 1 }
    $rv = 0; if (($ix + 1) -lt $GW) { if ($grid[$base + $ix + 1]) { $rv = 1 } }
    if ((($lv -bxor ($cv -bor $rv)) -eq 1)) { $grid[$nbase + $ix] = $true }
  }
}

$calib = $grid[14 * $GW + ((-3) + $Cone)]
if (-not $calib) {
  Write-Error "CALIBRATION FAILED: cell(14,-3) is not True. Refusing to report. Increase -Cone/-Rows."
  exit 1
}
Write-Output "calibration OK: cell(14,-3) = True  (matches cell_thirteenth_left_subdiag_closed_form_of_ge_three)"
Write-Output ""

function MeasurePool([int]$t0, [int]$P, [int]$K) {
  $pool = @()
  for ($j = 0; $j -lt $K; $j++) { $pool += $t0 + $j * $P }
  $prevPool = @($pool)
  $cw = -1
  $splits = 0
  for ($w = 0; $w -le $MaxW; $w++) {
    if ($pool.Count -le 1) { $cw = $w; break }
    $prevPool = @($pool)
    $idx = (-($w + 1)) + $Cone
    $nT = 0; $nF = 0
    foreach ($s in $pool) { if ($grid[$s * $GW + $idx]) { $nT++ } else { $nF++ } }
    if ($nT -gt 0 -and $nF -gt 0) { $splits++ }
    $keepT = ($nF -le $nT)
    $newPool = @()
    foreach ($s in $pool) {
      $bv = 0; if ($grid[$s * $GW + $idx]) { $bv = 1 }
      if ($keepT) { if ($bv -eq 1) { $newPool += $s } }
      else { if ($bv -eq 0) { $newPool += $s } }
    }
    $pool = $newPool
  }
  $Uend = $t0 + ($K - 1) * $P
  $uMax = -1
  foreach ($s in $prevPool) { if ($s -gt $uMax) { $uMax = $s } }
  $sv = -1
  if ($pool.Count -eq 1) { $sv = $pool[0] }
  [pscustomobject]@{
    # NOTE (EC-SIM-CASE, 4th instance): hashtable KEYS are case-insensitive too. An earlier version
    # of this literal used both `U` and `u` and was rejected with "Duplicate keys 'u' are not
    # allowed". Property names here are chosen to be case-distinct *and* spelled out.
    t0 = $t0; P = $P; K = $K; poolTop = $Uend
    collapseWidth = $cw; splits = $splits
    lastPair = (($prevPool | Sort-Object) -join ',')
    pairMax = $uMax; survivor = $sv
    DeficitU = $(if ($sv -ge 0) { $Uend - $uMax } else { -1 })
    DeficitS = $(if ($sv -ge 0) { $Uend - $sv } else { -1 })
    survIsPairMax = $(if ($sv -eq $uMax) { 1 } else { 0 })
    survIsPoolTop = $(if ($sv -eq $Uend) { 1 } else { 0 })
  }
}

$rec = @()
foreach ($t0 in 54, 57, 60, 63, 66, 75) {
  foreach ($P in 3, 4, 5, 6, 7, 8) {
    foreach ($K in 2, 3, 4, 5, 6, 8, 10, 12, 16) {
      $rec += MeasurePool $t0 $P $K
    }
  }
}

$csv = Join-Path $PSScriptRoot 'correlation_scan_results.csv'
$rec | Export-Csv -Path $csv -NoTypeInformation
Write-Output ("configurations: " + $rec.Count + "   csv: " + $csv)
Write-Output ("no collapse within MaxW=" + $MaxW + ": " + (($rec | Where-Object { $_.collapseWidth -lt 0 }).Count))
Write-Output ""

Write-Output "A. DeficitS = U - survivor, grouped by K"
$rec | Group-Object K | Sort-Object { [int]$_.Name } | ForEach-Object {
  $v = $_.Group | ForEach-Object { $_.DeficitS }
  $mn = ($v | Measure-Object -Minimum).Minimum
  $mx = ($v | Measure-Object -Maximum).Maximum
  $av = ($v | Measure-Object -Average).Average
  Write-Output ("   K={0,2}  n={1,3}  min={2,3}  mean={3,6:N1}  max={4,3}" -f $_.Name, $_.Count, $mn, $av, $mx)
}
Write-Output ""

Write-Output "B. DeficitS, grouped by P"
$rec | Group-Object P | Sort-Object { [int]$_.Name } | ForEach-Object {
  $v = $_.Group | ForEach-Object { $_.DeficitS }
  $av = ($v | Measure-Object -Average).Average
  $mx = ($v | Measure-Object -Maximum).Maximum
  Write-Output ("   P={0,2}  n={1,3}  mean={2,6:N1}  max={3,3}" -f $_.Name, $_.Count, $av, $mx)
}
Write-Output ""

$n = $rec.Count
$pm = ($rec | Measure-Object survIsPairMax -Sum).Sum
$pt = ($rec | Measure-Object survIsPoolTop -Sum).Sum
Write-Output "C. Survivor identity"
Write-Output ("   survivor = larger of last pair : {0}/{1}" -f $pm, $n)
Write-Output ("   survivor = smaller of last pair : {0}/{1}" -f ($n - $pm), $n)
Write-Output ("   survivor = pool top U          : {0}/{1}" -f $pt, $n)
Write-Output ""

Write-Output "D. Splits vs the pigeonhole floor ceil(log2 K)"
$rec | Group-Object K | Sort-Object { [int]$_.Name } | ForEach-Object {
  $k = [int]$_.Name
  $floor = [math]::Ceiling([math]::Log($k, 2))
  $mn = ($_.Group | Measure-Object splits -Minimum).Minimum
  $mx = ($_.Group | Measure-Object splits -Maximum).Maximum
  $viol = 'no'
  if ($mn -lt $floor) { $viol = 'YES' }
  Write-Output ("   K={0,2}  floor={1,2}  splits min={2,2}  max={3,2}  below-floor={4}" -f $k, $floor, $mn, $mx, $viol)
}
Write-Output ""

Write-Output "E. Collapse width, grouped by K"
$rec | Group-Object K | Sort-Object { [int]$_.Name } | ForEach-Object {
  $v = $_.Group | ForEach-Object { $_.collapseWidth }
  $mn = ($v | Measure-Object -Minimum).Minimum
  $mx = ($v | Measure-Object -Maximum).Maximum
  Write-Output ("   K={0,2}  cw min={1,2}  max={2,2}" -f $_.Name, $mn, $mx)
}
