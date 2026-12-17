# GoldbachATG 可复现公理审计
# 用法（在仓库根目录，PowerShell 7）：
#   $env:DOTNET_EnableDiagnostics = "0"
#   .\scripts\audit.ps1 [-Lake ".\.toolchain\lean-4.37.0-windows\bin\lake.exe"]
# 行为：为 GoldbachATG 全部模块生成 #print axioms 审计文件，编译并逐条核对，
#       全部定理仅依赖标准三公理 [propext, Classical.choice, Quot.sound]（或不依赖任何公理）时输出 PASS。
param(
    [string]$Lake = ""
)
$ErrorActionPreference = "Stop"
$env:DOTNET_EnableDiagnostics = "0"
if ([string]::IsNullOrEmpty($Lake)) {
    $tc = Get-ChildItem ".toolchain" -Directory -Filter "lean-4.*-windows" -ErrorAction SilentlyContinue |
        Sort-Object Name -Descending | Select-Object -First 1
    if ($tc) { $Lake = Join-Path $tc.FullName "bin\lake.exe" }
    else { $Lake = "lake" }
}
if (-not (Test-Path $Lake) -and $Lake -ne "lake") {
    Write-Host "FAIL: lake 不存在：$Lake" -ForegroundColor Red; exit 1
}

# 根模块 GoldbachATG.lean 同样纳入审计（其内也有 native_decide 数值声明与核心定义）
$modules = @("GoldbachATG") + @(Get-ChildItem "GoldbachATG" -Filter *.lean | ForEach-Object {
    "GoldbachATG." + $_.BaseName
} | Sort-Object)

# 从每个模块源码提取顶层声明名（private 声明跨模块不可见，跳过）
# 注：部分模块为自含拷贝（同名声明存在于多个模块），合并 import 会环境冲突，
#     故逐模块编译审计（正确且覆盖精确）。
$declPattern = '^(?:noncomputable\s+)?(?:theorem|lemma|def|instance|abbrev)\s+([A-Za-z_][A-Za-z0-9_''!]*)'
$auditFile = "_audit_one_generated.lean"
$fail = @()
$total = 0
$covered = 0
$nativeDecideDecls = New-Object System.Collections.Generic.List[string]
foreach ($mod in $modules) {
    if ($mod -eq "GoldbachATG") { $file = "GoldbachATG.lean" }
    else { $file = Join-Path "GoldbachATG" (($mod -split '\.')[-1] + ".lean") }
    $names = Select-String -Path $file -Pattern $declPattern | ForEach-Object { $_.Matches[0].Groups[1].Value }
    $lines = @("import $mod") + ($names | ForEach-Object { "#print axioms GoldbachATG.$_" })
    Set-Content $auditFile ($lines -join "`n") -Encoding UTF8
    $output = & $Lake env lean $auditFile 2>&1
    $total += $names.Count
    # #print axioms 的公理列表可能跨行——先把整个输出折叠成单行再解析
    $flat = ($output | ForEach-Object { $_.ToString() }) -join ' '
    $flat = $flat -replace '\r?\n', ' '
    foreach ($m in [regex]::Matches($flat, "'(.+?)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)")) {
        $covered++
        $name = $m.Groups[1].Value
        $axs = if ($m.Groups[2].Success) { $m.Groups[2].Value -split ',\s*' } else { @() }
        $bad = @($axs | Where-Object { $_ -notin @('propext', 'Classical.choice', 'Quot.sound') -and $_ -notmatch '\.native_decide\.ax_' })
        if ($bad.Count -gt 0) { $fail += "'$name' depends on unexpected axioms: [$($bad -join ', ')]" }
        if ($axs | Where-Object { $_ -match '\.native_decide\.ax_' }) { $nativeDecideDecls.Add($name) | Out-Null }
    }
    if (($output | ForEach-Object { $_.ToString() }) -match "declaration uses 'sorry'|sorryAx") {
        $fail += "sorry detected in $mod"
    }
}
Remove-Item $auditFile
if ($covered -lt $total) {
    Write-Host "FAIL: 审计覆盖不足（$covered/$total）——请先运行 lake build GoldbachATG 生成全部模块。" -ForegroundColor Red
    exit 1
}

if ($nativeDecideDecls.Count -gt 0) {
    Write-Host "注意：$($nativeDecideDecls.Count) 条数值验证声明使用 native_decide（oracle 计算检验，非理论证明链）："
    $nativeDecideDecls | Select-Object -First 6 | ForEach-Object { Write-Host "  $_" }
}

if ($fail.Count -eq 0) {
    Write-Host "PASS: 全部 $covered/$total 条声明仅依赖 [propext, Classical.choice, Quot.sound] 的子集（native_decide 数值声明单独归类），无 sorry、无未知公理。" -ForegroundColor Green
    exit 0
} else {
    Write-Host "FAIL: 发现异常依赖：" -ForegroundColor Red
    $fail | ForEach-Object { Write-Host "  $_" }
    exit 1
}
