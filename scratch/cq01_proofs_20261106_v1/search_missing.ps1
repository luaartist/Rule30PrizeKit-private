# search_missing.ps1 -- workspace-wide git grep for the missing CQ identifiers
$root = 'C:\Users\walla\source\repos'
$pattern = 'Q01Gap|Rule30GateTrap|emptyCol1Trace|Unbounded010|cq01Empty_of_unbounded_driver'
$repos = Get-ChildItem $root -Directory | Where-Object { Test-Path "$($_.FullName)\.git" }
Write-Host "git repos found: $($repos.Count)"
$hits = @()
$scanned = 0
foreach ($r in $repos) {
    Push-Location $r.FullName
    $out = git grep -l -E $pattern -- '*.lean' '*.md' '*.py' '*.cs' '*.wl' '*.tex' '*.thy' 2>$null
    if ($LASTEXITCODE -eq 0 -and $out) {
        foreach ($f in $out) { $hits += "$($r.Name)/$f" }
    }
    $scanned++
    Pop-Location
    if ($scanned % 15 -eq 0) { Write-Host "  ...$scanned repos scanned" }
}
Write-Host "scanned $scanned repos"
if ($hits) {
    Write-Host "HITS:"
    $hits | ForEach-Object { "  $_" }
} else {
    Write-Host "NO HITS: none of the missing identifiers exists in any tracked source file of any git repo"
}
