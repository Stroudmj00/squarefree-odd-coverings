# Run from Windows PowerShell or pwsh. Changes to the process environment
# are scoped to this script and reverted on exit. No source generation.
$ErrorActionPreference = 'Stop'
$oldThreads = $env:LEAN_NUM_THREADS
$oldLeanPath = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '1'
    $env:LEAN_PATH = ''
    $version = lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.29\.1[,)]') {
        throw "Expected Lean 4.29.1. Got $version"
    }
    Write-Output $version
    lake build Audit
    if ($LASTEXITCODE -ne 0) { throw 'Build failed.' }
    lake env leanchecker -v Audit Weighted
    if ($LASTEXITCODE -ne 0) { throw 'Kernel replay failed.' }
    $lines = @(lake env lean -j1 -M 1450 Audit.lean)
    if ($LASTEXITCODE -ne 0) { throw 'Axiom inspection failed.' }
    $entries = @(Get-Content -LiteralPath 'Audit.lean' | Where-Object { $_ -match '^#print axioms ' })
    if ($entries.Count -lt 294) { throw 'Missing checks in Audit.lean.' }
    foreach ($entry in $entries) {
        $name = $entry.Substring(('#print axioms ').Length).Trim()
        $hit = @($lines | Where-Object { $_.StartsWith("'$name' ") })
        if ($hit.Count -ne 1) { throw "No unique axiom report for $name" }
        if ($hit[0] -match 'does not depend on any axioms$') { continue }
        if ($hit[0] -notmatch 'depends on axioms: \[([^\]]*)\]$') {
            throw "Unexpected axiom report for $name"
        }
        foreach ($axiom in ($Matches[1] -split ', ')) {
            if ($axiom -notin @('propext','Classical.choice','Quot.sound')) {
                throw "Unexpected axiom $axiom for $name"
            }
        }
    }
    Write-Output "Checked $($entries.Count) standard-axiom reports."
    $trust = @(lake env lean -j1 -M 1450 checks/Trust.lean)
    $result = $LASTEXITCODE
    $trust | Write-Output
    if ($result -ne 0 -or $trust -notcontains 'All dependency sets matched.') {
        throw 'Final theorem dependency check failed.'
    }
    Write-Output 'Verified the stated bounds with the listed native computations.'
} finally {
    Pop-Location
    $env:LEAN_NUM_THREADS = $oldThreads
    $env:LEAN_PATH = $oldLeanPath
}
