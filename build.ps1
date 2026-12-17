param([Parameter(Mandatory=$true)][string]$Lean)
$ErrorActionPreference = 'Stop'
$Lean = (Resolve-Path -LiteralPath $Lean).Path
$Root = $PSScriptRoot
$Build = Join-Path $Root '.build'
New-Item -ItemType Directory -Force $Build | Out-Null
$env:LEAN_PATH = $Build
$log = Join-Path $Root 'build.log'
$version = & $Lean --version
if ($version -notmatch '4\.37\.0') { throw "Expected Lean 4.37.0, got: $version" }
$version | Set-Content -Encoding utf8 $log
$modules = @('Comparisons','RankMatrices','ColumnRank','AdaptiveRank','Decision',
  'FiniteGeometry','AffineFiber','TreeDivisibility','SpanEnumeration','MatrixEnumeration',
  'RankElimination','Batch','RankUpper','Flatten','RankCountArithmetic','RankExact')
Push-Location $Root
try {
  foreach ($module in $modules) {
    "=== $module ===" | Tee-Object -FilePath $log -Append
    & $Lean -DwarningAsError=true -o (Join-Path $Build "$module.olean") "$module.lean" 2>&1 | Tee-Object -FilePath $log -Append
    $exit = $LASTEXITCODE
    "exit=$exit" | Tee-Object -FilePath $log -Append
    if ($exit -ne 0) { throw "$module failed (exit=$exit)" }
  }
  'ALL MODULES PASSED' | Tee-Object -FilePath $log -Append
} finally {
  Pop-Location
}
