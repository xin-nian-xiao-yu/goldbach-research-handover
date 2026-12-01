param([Parameter(Mandatory=$true)][string]$Repo)
$ErrorActionPreference='Stop'
$root=(Resolve-Path -LiteralPath $Repo).Path
Push-Location (Join-Path $root 'lean')
try {
    $rev=git rev-parse HEAD
    if ($LASTEXITCODE -ne 0 -or $rev -ne '283c9e5ca7d98c94e61df46e3c8a53bd167f82c1') { throw 'Wrong repository revision' }
    $version=lake env lean --version
    if ($LASTEXITCODE -ne 0 -or "$version" -notmatch 'version 4\.36\.0,') {throw 'Expected Lean 4.36.0'}
    $src=Join-Path (Split-Path $PSScriptRoot -Parent) 'lean/WindowChecks'
    $order=@('LongWindowRightHalf','TailAbsorption','ShortWindowCounting','ExceptionalUnion','SlidingWindowOverlap','ZeroWindows','ExplicitFormulaBridge','UnconditionalPartial','CubeRootRightWindow','VarianceImpliesShortWindow','MidAndShort','FinalSkeleton','ZeroCountBridge','SharpExplicitFormula','UnconditionalUtils','ResearchArchive')
    New-Item -ItemType Directory -Force WindowChecks,.lake/build/lib/lean/WindowChecks | Out-Null
    foreach($n in $order){
        $from=Join-Path $src "$n.lean"
        $to="WindowChecks/$n.lean"
        if(Test-Path -LiteralPath $to){
            if((Get-FileHash $from).Hash -ne (Get-FileHash $to).Hash){throw "Existing source differs: $to"}
        } else {Copy-Item -LiteralPath $from -Destination $to}
    }
    lake exe cache get
    if($LASTEXITCODE){throw 'Mathlib cache failed'}
    lake build Conjectures.Cuts.Taskae971b73dde6b5019af37380 Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2 Conjectures.Goldbach.GmDirichletZeroCount ResearchSupport.GRHSource.Statements
    if($LASTEXITCODE){throw 'Upstream build failed'}
    foreach($n in $order){
        Write-Host "Checking $n"
        lake env lean -o ".lake/build/lib/lean/WindowChecks/$n.olean" "WindowChecks/$n.lean"
        if($LASTEXITCODE){throw "Failed: $n"}
    }
} finally {Pop-Location}
