# probe_orcol_density.ps1 — the density/gap structure behind `periodic_window`, and the §1v target
#
# WHY THIS PROBE
#   `Rule30MaskedJen.periodic_window` gives only "every doubling interval contains ONE bad time".
#   The finish would need "MANY bad times". Two questions decide whether that is reachable:
#
#   A. BAD-TIME DENSITY AND GAPS.
#      Bad(s,P) := cell s 0 = false  AND  cell s 1 <> cell (s+P) 1.
#      Reason: where the centre is white, `orCol 0 = cell s 0 || cell s 1` equals `cell s 1`, so
#      `orCol 0` is P-periodic there exactly when `cell s 1 = cell (s+P) 1`. `periodic_window`
#      asserts at least one bad time; a density argument needs many. Under iid fair bits the
#      density is 1/2 and the expected max gap over N white times is about log2 N. A max gap far
#      above that is a real signal; a density at 1/2 kills the counting upgrade.
#
#   B. THE §1v TARGET, MEASURED.
#      For a white phase r mod P, the sequence u_n = cell (t0 + r + n*P) 1. `35do` says that under
#      `hcenter`, "column -1 eventually periodic" is equivalent to `u_n` being eventually periodic
#      on every white phase. So: for the REAL orbit, how long does `u_n` look periodic with a small
#      period before it breaks? That prefix length is the measured analogue of the `T - 24` gap.
#
# CALIBRATION: aborts unless cell(14,-3) = True (module-proved).
# NAMING: distinct names only (EC-SIM-CASE, five prior collisions).

param([int]$Cone = 200, [int]$Rows = 200, [int]$Qmax = 6)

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
  Write-Error "CALIBRATION FAILED: cell(14,-3) is not True."
  exit 1
}
Write-Output "calibration OK: cell(14,-3) = True"
Write-Output ""

function CellBit([int]$tu, [int]$xu) {
  $idxu = $xu + $Cone
  if ($tu -lt 0 -or $tu -gt $Rows) { return 0 }
  if ($idxu -lt 0 -or $idxu -ge $GW) { return 0 }
  if ($grid[$tu * $GW + $idxu]) { return 1 } else { return 0 }
}

Write-Output "A. bad-time density and max gap   (baseline: density 1/2, max gap ~ log2(white))"
Write-Output "   P   white   bad   density   maxgap   maxgap/P   log2(white)"
for ($Pval = 3; $Pval -le 12; $Pval++) {
  $whiteN = 0; $badN = 0; $curGap = 0; $maxGap = 0
  for ($Sval = 0; $Sval -le ($Rows - $Pval); $Sval++) {
    if ((CellBit $Sval 0) -eq 0) {
      $whiteN = $whiteN + 1
      if ((CellBit $Sval 1) -ne (CellBit ($Sval + $Pval) 1)) {
        $badN = $badN + 1; $curGap = 0
      } else {
        $curGap = $curGap + 1
        if ($curGap -gt $maxGap) { $maxGap = $curGap }
      }
    }
  }
  $dens = 0.0; if ($whiteN -gt 0) { $dens = $badN / $whiteN }
  $gapsPer = 0.0; if ($Pval -gt 0) { $gapsPer = $maxGap / $Pval }
  $lg = [math]::Log([math]::Max($whiteN, 2), 2)
  Write-Output ("  {0,3} {1,6} {2,5} {3,9:N3} {4,8} {5,9:N2} {6,11:N1}" -f $Pval, $whiteN, $badN, $dens, $maxGap, $gapsPer, $lg)
}

Write-Output ""
Write-Output "B. §1v target: how long does u_n = cell(t0+r+nP, 1) look periodic on a white phase?"
Write-Output "   (bestLen = longest initial run consistent with SOME period q <= $Qmax)"
Write-Output "   t0    P    r   len  bestLen  bestQ"
foreach ($T0v in 54, 60, 75) {
  for ($Pval = 3; $Pval -le 8; $Pval++) {
    for ($Rval = 0; $Rval -lt $Pval; $Rval++) {
      if ((CellBit ($T0v + $Rval) 0) -eq 0) {
        $seq = New-Object 'System.Collections.Generic.List[int]'
        $nn = 0
        while (($T0v + $Rval + $nn * $Pval) -le $Rows) {
          $seq.Add((CellBit ($T0v + $Rval + $nn * $Pval) 1))
          $nn = $nn + 1
        }
        if ($seq.Count -ge 3) {
          $bestLen = 0; $bestQ = 0
          for ($qq = 1; $qq -le $Qmax; $qq++) {
            $okLen = $seq.Count - $qq
            for ($ii = 0; $ii -lt ($seq.Count - $qq); $ii++) {
              if ($seq[$ii] -ne $seq[$ii + $qq]) { $okLen = $ii; break }
            }
            if ($okLen -gt $bestLen) { $bestLen = $okLen; $bestQ = $qq }
          }
          Write-Output ("  {0,4} {1,4} {2,4} {3,5} {4,8} {5,6}" -f $T0v, $Pval, $Rval, $seq.Count, $bestLen, $bestQ)
        }
      }
    }
  }
}
