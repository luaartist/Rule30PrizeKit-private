# probe_uniform_baseline_deviation.ps1 — deviation test against the uniform survivor baseline
#
# HYPOTHESIS UNDER TEST
#   If the survivor is uniform over the pool {t0, t0+P, ..., t0+(K-1)P}, then
#       E[DeficitS] = E[U - survivor] = (1/K) * sum_{i<K} (U - (t0 + iP)) = P*(K-1)/2 .
#   Across an equally weighted P = 3..8 grid that is 2.75*(K-1). So growth in K and a minimum of
#   0 are BOTH compatible with the baseline, and neither is evidence of structure.
#
# WHAT THIS SCRIPT REPORTS (descriptive, not a hypothesis test)
#   D1  observed mean DeficitS vs P*(K-1)/2, grouped by K
#   D2  mean normalised rank r = (survivor - t0) / (P*(K-1)) in [0,1] vs the uniform mean 0.5
#   D3  decile histogram of r vs n/10 per bin
#   D4  survivor = pool top, observed vs sum(1/K) expected under uniformity
#   D5  mean normalised rank grouped by t0, and by P  (looking for parameter dependence)
#
# HONESTY NOTE
#   All configurations are evaluated on ONE spacetime diagram (single seed). They are therefore NOT
#   independent draws, and no p-value here is meaningful. These are descriptive deviations of a chosen
#   parameter grid, nothing more. Matching them does not establish that position carries no
#   information; deviating from them does not establish a law.
#
# CALIBRATION (aborts if it fails)
#   cell(14,-3) must be True — module: cell_thirteenth_left_subdiag_closed_form_of_ge_three at t = 3.
#
# USAGE
#   powershell -NoProfile -ExecutionPolicy Bypass -File .\probe_uniform_baseline_deviation.ps1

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
  Write-Error "CALIBRATION FAILED: cell(14,-3) is not True. Refusing to report."
  exit 1
}
Write-Output "calibration OK: cell(14,-3) = True"
Write-Output ""

function MeasurePoolDev([int]$T0val, [int]$Pval, [int]$Kval) {
  $pool = @()
  for ($j = 0; $j -lt $Kval; $j++) { $pool += $T0val + $j * $Pval }
  $prevPool = @($pool)
  for ($w = 0; $w -le $MaxW; $w++) {
    if ($pool.Count -le 1) { break }
    $prevPool = @($pool)
    $idx = (-($w + 1)) + $Cone
    $nT = 0; $nF = 0
    foreach ($s in $pool) { if ($grid[$s * $GW + $idx]) { $nT++ } else { $nF++ } }
    $keepT = ($nF -le $nT)
    $newPool = @()
    foreach ($s in $pool) {
      $bv = 0; if ($grid[$s * $GW + $idx]) { $bv = 1 }
      if ($keepT) { if ($bv -eq 1) { $newPool += $s } } else { if ($bv -eq 0) { $newPool += $s } }
    }
    $pool = $newPool
  }
  if ($pool.Count -ne 1) { return $null }
  $sv = $pool[0]
  $Uend = $T0val + ($Kval - 1) * $Pval
  $xRank = [int](($sv - $T0val) / $Pval)
  $rNorm = 0.0
  if ($Kval -gt 1) { $rNorm = $xRank / ($Kval - 1) }
  [pscustomobject]@{
    t0 = $T0val; P = $Pval; K = $Kval
    poolTop = $Uend; survivor = $sv; rank = $xRank; rNorm = $rNorm
    DeficitS = $Uend - $sv
    baseline = $Pval * ($Kval - 1) / 2.0
    isTop = $(if ($sv -eq $Uend) { 1 } else { 0 })
  }
}

$rec = @()
foreach ($a in 54, 57, 60, 63, 66, 75) {
  foreach ($b in 3, 4, 5, 6, 7, 8) {
    foreach ($c2 in 2, 3, 4, 5, 6, 8, 10, 12, 16) {
      $m = MeasurePoolDev $a $b $c2
      if ($null -ne $m) { $rec += $m }
    }
  }
}
$n = $rec.Count
$rec | Export-Csv -Path (Join-Path $PSScriptRoot 'uniform_baseline_results.csv') -NoTypeInformation
Write-Output ("configurations with a surviving singleton: " + $n)
Write-Output ""

Write-Output "D1. mean DeficitS vs uniform baseline 2.75*(K-1)"
$rec | Group-Object K | Sort-Object { [int]$_.Name } | ForEach-Object {
  $obs = ($_.Group | ForEach-Object { $_.DeficitS } | Measure-Object -Average).Average
  $bl = ($_.Group | ForEach-Object { $_.baseline } | Measure-Object -Average).Average
  Write-Output ("   K={0,2}  observed={1,6:N2}  baseline={2,6:N2}  delta={3,6:N2}  ratio={4,5:N2}" -f $_.Name, $obs, $bl, ($obs - $bl), $(if ($bl -gt 0) { $obs / $bl } else { 0 }))
}
Write-Output ""

$vals = @($rec | ForEach-Object { $_.rNorm })
$mr = ($vals | Measure-Object -Average).Average
$varAcc = 0.0
foreach ($v in $vals) { $varAcc += ($v - $mr) * ($v - $mr) }
$sd = 0.0
if ($vals.Count -gt 1) { $sd = [math]::Sqrt($varAcc / ($vals.Count - 1)) }
# Baseline sd under uniform rank: E[Var] + Var[E]; Var[E] = 0 because E[r] = 0.5 for every K.
$expVarAcc = 0.0
foreach ($q in $rec) {
  $Kq = [int]$q.K
  if ($Kq -gt 1) { $expVarAcc += ($Kq + 1.0) / (12.0 * ($Kq - 1.0)) }
}
$expSd = [math]::Sqrt($expVarAcc / $n)
Write-Output "D2. normalised rank r in [0,1]"
Write-Output ("   mean r = {0:N4}   baseline 0.5000" -f $mr)
Write-Output ("   sd     = {0:N4}   baseline {1:N4}   (discrete-uniform mixture, not 1/sqrt(12)=0.2887)" -f $sd, $expSd)
Write-Output ""

Write-Output "D3. decile histogram of r  (baseline is the DISCRETE uniform rank, computed per K)"
$bins = New-Object 'int[]' 10
foreach ($q in $rec) { $b = [int][math]::Floor($q.rNorm * 10); if ($b -gt 9) { $b = 9 }; $bins[$b]++ }
$expBins = New-Object 'double[]' 10
foreach ($q in $rec) {
  $Kq = [int]$q.K
  for ($x = 0; $x -lt $Kq; $x++) {
    $rv = 0.0
    if ($Kq -gt 1) { $rv = $x / ($Kq - 1.0) }
    $b = [int][math]::Floor($rv * 10); if ($b -gt 9) { $b = 9 }
    $expBins[$b] += 1.0 / $Kq
  }
}
for ($d = 0; $d -lt 10; $d++) {
  $ratio = 0.0
  if ($expBins[$d] -gt 0) { $ratio = $bins[$d] / $expBins[$d] }
  Write-Output ("   [{0:N1},{1:N1})  obs={2,4}  exp={3,6:N1}  ratio={4,5:N2}" -f ($d / 10.0), (($d + 1) / 10.0), $bins[$d], $expBins[$d], $ratio)
}
Write-Output ""

$obsTop = ($rec | Measure-Object isTop -Sum).Sum
$expTop = 0.0
foreach ($q in $rec) { $expTop += 1.0 / $q.K }
Write-Output "D4. survivor = pool top"
Write-Output ("   observed {0}/{1} = {2:P1}   expected under uniformity {3:N1} = {4:P1}" -f $obsTop, $n, ($obsTop / $n), $expTop, ($expTop / $n))

$atZero = @($rec | Where-Object { $_.rank -eq 0 }).Count
$atLast = @($rec | Where-Object { $_.rank -eq ($_.K - 1) }).Count
Write-Output ("   rank = 0 (earliest candidate): observed {0}  expected {1:N1}" -f $atZero, $expTop)
Write-Output ("   rank = K-1 (latest candidate): observed {0}  expected {1:N1}" -f $atLast, $expTop)
Write-Output ("   either endpoint: observed {0}/{1} = {2:P1}   expected {3:N1} = {4:P1}" -f ($atZero + $atLast), $n, (($atZero + $atLast) / $n), (2 * $expTop), ((2 * $expTop) / $n))
Write-Output ""

Write-Output "D5. mean normalised rank by parameter (looking for dependence)"
Write-Output "   by t0:"
$rec | Group-Object t0 | Sort-Object { [int]$_.Name } | ForEach-Object {
  $v = ($_.Group | ForEach-Object { $_.rNorm } | Measure-Object -Average).Average
  Write-Output ("     t0={0,3}  mean r={1,6:N4}  n={2}" -f $_.Name, $v, $_.Count)
}
Write-Output "   by P:"
$rec | Group-Object P | Sort-Object { [int]$_.Name } | ForEach-Object {
  $v = ($_.Group | ForEach-Object { $_.rNorm } | Measure-Object -Average).Average
  Write-Output ("     P={0,2}   mean r={1,6:N4}  n={2}" -f $_.Name, $v, $_.Count)
}
