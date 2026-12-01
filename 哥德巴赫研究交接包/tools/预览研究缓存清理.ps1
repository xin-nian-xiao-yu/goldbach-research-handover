[CmdletBinding(SupportsShouldProcess=$true,ConfirmImpact='High')]
param([switch]$Apply,[switch]$ElanTemp,[switch]$Build,[switch]$MockOnly)

$ErrorActionPreference = 'Stop'
if (-not ($ElanTemp -or $Build -or $MockOnly)) { $Build = $true }
$workspace = (Resolve-Path -LiteralPath $PSScriptRoot).ProviderPath
$repo = Join-Path $workspace 'goldbach-work'
if (-not (Test-Path -LiteralPath (Join-Path $repo 'lean/lean-toolchain') -PathType Leaf)) {
    throw 'Expected project not found.'
}
$targets = @()
if ($Build) { $targets += Join-Path $repo 'lean/.lake/build' }
elseif ($MockOnly) {
    $targets += Join-Path $repo 'lean/.lake/build/lib/lean/WindowChecks/ShiuTailMock.olean'
}
if ($ElanTemp) { $targets += Join-Path $env:USERPROFILE '.elan/tmp' }

foreach ($item in $targets) {
    $path = [IO.Path]::GetFullPath($item)
    if (-not (Test-Path -LiteralPath $path)) { Write-Output "Absent: $path"; continue }
    $resolved = (Resolve-Path -LiteralPath $path).ProviderPath
    if ($resolved -ne $path) { throw "Unexpected target: $resolved" }
    for ($entry = Get-Item -Force -LiteralPath $path; $null -ne $entry;) {
        if ($entry.Attributes -band [IO.FileAttributes]::ReparsePoint) { throw "Link: $($entry.FullName)" }
        $parentPath = [IO.Path]::GetDirectoryName($entry.FullName)
        if (-not $parentPath) { break }
        $entry = Get-Item -Force -LiteralPath $parentPath
    }
    # Walk without following links; abort if anything besides expected artifacts is encountered.
    $stack = [Collections.Generic.Stack[string]]::new()
    $stack.Push($path)
    [long]$bytes = 0
    while ($stack.Count) {
        $node = Get-Item -Force -LiteralPath ($stack.Pop())
        if (($node.Attributes -band [IO.FileAttributes]::ReparsePoint) -or
            $node.Name -match '(?i)lease|claim|^\.git$|\.lean$') { throw "Protected: $($node.FullName)" }
        if ($node.PSIsContainer) {
            foreach ($child in (Get-ChildItem -Force -LiteralPath $node.FullName)) { $stack.Push($child.FullName) }
        } else { $bytes += $node.Length }
    }
    Write-Output ('{0:N1} MiB   {1}' -f ($bytes/1MB),$path)
    if ($Apply -and $PSCmdlet.ShouldProcess($path,'Remove validated cache')) {
        Remove-Item -LiteralPath $path -Recurse -Force
    }
}
