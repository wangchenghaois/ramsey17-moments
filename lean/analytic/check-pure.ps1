$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot
$env:LEAN_PATH = $PSScriptRoot
foreach ($module in "Model","Algebra","Blocks","Patterns","Expansion","Fourier","Weighted","Contraction","Analytic") {
  lean -s65536 -o "$module.olean" "$module.lean"
  if ($LASTEXITCODE -ne 0) { throw "Failed in $module" }
}
