# probe_compensation_lifetime.ps1 — is the compensating split a structure or a one-step coincidence?
#
# THE QUESTION
#   At the last 2->1 split of width j*, the pool is [t,u] and theorem 35ck pins the local geometry:
#       centre false at t+j* and u+j*, left neighbours differ, right neighbours differ, and the next
#       centre is xor(L,R) for both. Because L and R BOTH flip, the xor is preserved — the split is
#       "compensated".
#
#   The pool dies at j*, but the two TIMES t and u are just numbers: they keep evolving. So the
#   question is well posed:
#       does the compensated pattern (centre agree, both neighbours disagree) PERSIST for d > j*,
#       or is it a single-step coincidence?
#
#   Structure  -> the pair is a trackable object that outlives the event; something to build on.
#   Passing    -> it is an artefact of the width at which the pool happened to die.
#
# OUTPUT
#   per configuration: j*, the pair, and a 21-character pattern for d = j* .. j*+20
#       'Y' = compensated at that d   (centre equal, left differs, right differs)
#       '.' = not
#   plus the length of the unbroken compensated run starting at j*.
#
# CALIBRATION (aborts if it fails)
#   cell(14,-3) = True — module: cell_thirteenth_left_subdiag_closed_form_of_ge_three at t = 3.
#
# NOTE ON NAMING (EC-SIM-CASE, five instances this session)
#   PowerShell names are case-insensitive; $T/$t, $W/$w, $U/$u, hashtable keys, and built-in aliases
#   have each already produced a false result. Every name below is deliberately distinct.

param(
  [int]$Cone = 200,
  [int]$Rows = 188,
  [int]$MaxW = 60,
  [int]$Horizon = 20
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
if (-not $grid[14 * $GW + ((-3) + $Cone)]) {
  Write-Error "CALIBRATION FAILED: cell(14,-3) is not True. Refusing to report."
  exit 1
}
Write-Output "calibration OK: cell(14,-3) = True"
Write-Output ""

function CellBit([int]$tt2, [int]$xx) {
  $idx2 = $xx + $Cone
  if ($tt2 -lt 0 -or $tt2 -gt $Rows) { return 0 }
  if ($idx2 -lt 0 -or $idx2 -ge $GW) { return 0 }
  if ($grid[$tt2 * $GW + $idx2]) { return 1 } else { return 0 }
}

function CmpLife([int]$t0, [int]$P, [int]$K) {
  $pool = @()
  for ($j = 0; $j -lt $K; $j++) { $pool += $t0 + $j * $P }
  $prevPool = @($pool)
  $jstar = -1
  $pairLo = -1
  $pairHi = -1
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
      if ($keepT) { if ($bv -eq 1) { $newPool += $s } }
      else { if ($bv -eq 0) { $newPool += $s } }
    }
    if (($pool.Count -eq 2) -and ($newPool.Count -eq 1)) {
      $jstar = $w; $pairLo = $prevPool[0]; $pairHi = $prevPool[1]
    }
    $pool = $newPool
  }
  if ($jstar -lt 0) { return $null }

  $pat = ''
  $runLen = 0
  $runOpen = $true
  for ($dd = 0; $dd -le $Horizon; $dd++) {
    # offset must be j* + dd: theorem 35ck pins the compensated pattern at d = j*, not at d = 0.
    $ta = $pairLo + $jstar + $dd
    $tb = $pairHi + $jstar + $dd
    $cEq = ((CellBit $ta 0) -eq (CellBit $tb 0))
    $lDf = ((CellBit $ta -1) -ne (CellBit $tb -1))
    $rDf = ((CellBit $ta 1) -ne (CellBit $tb 1))
    $comp = ($cEq -and $lDf -and $rDf)
    if ($comp) { $pat += 'Y' } else { $pat += '.' }
    if ($runOpen -and $comp) { $runLen = $runLen + 1 } else { $runOpen = $false }
  }
  # NOTE: 35ck is stated UNDER hcenter. Its compensated geometry therefore CANNOT be used as a
  # calibration invariant on the real orbit -- an earlier version of this script asserted it and
  # aborted on the first configuration, which was the correct behaviour for a wrong assumption.
  # What is measured instead: does the pattern occur at d=j*, and does it persist?
  [pscustomobject]@{
    t0 = $t0; P = $P; K = $K
    jstar = $jstar; pairLo = $pairLo; pairHi = $pairHi; gapP = ($pairHi - $pairLo) / $P
    comp_at_jstar = $pat.Substring(0, 1)
    pattern = $pat; runLen = $runLen
  }
}

$cfg = @(
  @(54, 3, 4), @(54, 3, 8), @(54, 3, 16), @(54, 4, 4), @(54, 4, 8),
  @(54, 5, 4), @(54, 5, 8), @(54, 6, 8), @(54, 7, 8), @(54, 8, 8),
  @(54, 10, 8), @(54, 12, 8), @(60, 3, 8), @(75, 5, 8)
)

$res = @()
Write-Output ("d = j* .. j*+$Horizon    'Y' = centre equal AND left differs AND right differs")
Write-Output "cfg                j*   pair        gap   run  pattern"
foreach ($c in $cfg) {
  $r = CmpLife $c[0] $c[1] $c[2]
  if ($null -eq $r) { Write-Output ("t0={0} P={1} K={2}  no 2->1 split found" -f $c[0], $c[1], $c[2]); continue }
  $res += $r
  Write-Output ("t0={0,2} P={1,2} K={2,2}  {3,2}  [{4},{5}]  {6,3}P  {7,3}  {8}" -f $r.t0, $r.P, $r.K, $r.jstar, $r.pairLo, $r.pairHi, $r.gapP, $r.runLen, $r.pattern)
}

Write-Output ""
Write-Output "--- aggregate ---"
$n = $res.Count
$atLeast2 = @($res | Where-Object { $_.runLen -ge 2 }).Count
$atLeast3 = @($res | Where-Object { $_.runLen -ge 3 }).Count
$maxRun = ($res | Measure-Object runLen -Maximum).Maximum
Write-Output ("  configurations with a 2->1 split : {0}/{1}" -f $n, $cfg.Count)
Write-Output ("  compensated run length == 1      : {0}   (a single-step coincidence)" -f ($n - $atLeast2))
Write-Output ("  compensated run length >= 2      : {0}" -f $atLeast2)
Write-Output ("  compensated run length >= 3      : {0}" -f $atLeast3)
Write-Output ("  maximum compensated run          : {0}" -f $maxRun)

$res | Export-Csv -Path (Join-Path $PSScriptRoot 'compensation_lifetime_results.csv') -NoTypeInformation
Write-Output ""
Write-Output ("wrote " + (Join-Path $PSScriptRoot 'compensation_lifetime_results.csv'))
