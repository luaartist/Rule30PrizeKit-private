# rule30_subdiag_sim.ps1
# Calibration tool ONLY. Rule 30 from a single seed: cell(0,p) = (p = 0).
# Local rule: cell(t+1,c) = cell(t,c-1) XOR (cell(t,c) OR cell(t,c+1)).
#
# CAUTION: the cone half-width C must satisfy C >= 2*T, otherwise values near the array edge
# are silently wrong. This bug produced a bogus mismatch at s = 28 in an earlier run.
#
# Purpose: reproduce the module's ALREADY-PROVED closed forms as a sanity check on the tool.
# It backs no claim. It is NOT evidence for or against any periodicity statement.
#
# Usage:  powershell -File rule30_subdiag_sim.ps1 -C 130 -T 60 -MaxS 30
param(
  [int]$C = 130,
  [int]$T = 60,
  [int]$MaxS = 30
)

$W = 2 * $C + 1
$g = New-Object 'bool[]' (($T + 1) * $W)
$g[$C] = $true

for ($t = 0; $t -lt $T; $t++) {
  $b = $t * $W
  $nb = ($t + 1) * $W
  for ($i = 0; $i -lt $W; $i++) {
    $l = 0
    if (($i - 1) -ge 0) { if ($g[$b + $i - 1]) { $l = 1 } }
    $c = 0
    if ($g[$b + $i]) { $c = 1 }
    $r = 0
    if (($i + 1) -lt $W) { if ($g[$b + $i + 1]) { $r = 1 } }
    $v = $l -bxor ($c -bor $r)
    if ($v -eq 1) { $g[$nb + $i] = $true }
  }
}

Write-Output "cone half-width C = $C   rows T = $T   (require C >= 2*T = $(2 * $T))"
Write-Output "  s | d11  pred(s%4=3) | d26  pred(s%4!=2)"
$bad11 = @()
$bad26 = @()
for ($s = 1; $s -le $MaxS; $s++) {
  $idx = $C - $s
  $a11 = $g[($s + 11) * $W + $idx]
  $a26 = $g[($s + 26) * $W + $idx]
  $p11 = (($s % 4) -eq 3)
  $p26 = (($s % 4) -ne 2)
  if ($a11 -ne $p11) { $bad11 += $s }
  if ($a26 -ne $p26) { $bad26 += $s }
  Write-Output ("{0,3} | {1,-5} {2,-11} | {3,-5} {4}" -f $s, $a11, $p11, $a26, $p26)
}
Write-Output ""
Write-Output ("11th sub-diagonal mismatches vs decide(s%4=3): " + ($(if ($bad11.Count -eq 0) { 'none' } else { $bad11 -join ',' })))
Write-Output ("26th sub-diagonal mismatches vs decide(s%4!=2): " + ($(if ($bad26.Count -eq 0) { 'none' } else { $bad26 -join ',' })))
Write-Output ""
Write-Output "Expected from the module's proven closed forms:"
Write-Output "  11th --- cell_eleventh_left_subdiag_closed_form : decide (s % 4 = 3), ALL s"
Write-Output "  26th --- cell_twenty_sixth_left_subdiag_closed_form_of_ge_fifteen : decide (s % 4 != 2), s >= 15"
Write-Output "  The simulation additionally matches the 26th form from s = 3 (deviation only at s = 1, 2)."
Write-Output "  That observation is OUT OF KERNEL and backs no theorem."
