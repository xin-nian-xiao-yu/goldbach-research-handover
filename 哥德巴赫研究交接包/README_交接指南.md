# 交接指南

## 接手后的第一小时

先读《数学报告》第 1、2、4 节。打开 lean/WindowChecks/FinalSkeleton.lean，看清最终目标和仍需传入的六项前提。再打开 ZeroCountBridge.lean 的 primitiveCount、primitiveUnitBox 和 primitiveKernel；模数一致的零点计数已经解决。ResearchArchive.lean 是可独立编译的早期快照，与分文件版有同名声明，使用时选相应的入口单独导入。

建议下一个研究问题：在 q=1、H≈Y^(1/4)、T≈Y^(7/8) 这个检验点，能否得到两个端带之差的滑动均方节省？先明确端点、权重、T 的范围和常数对 q 的一致性，再推广到本原及诱导特征。可从 Grimmelt 论文的定理 1.1、引理 3.3 与命题 2.1 阅读起，按《数学报告》第 4 节检验拟引用的估计。若专攻无条件中段，先解决 X^(1/16)≤H<X^(1/3) 的全窗估计。已有立方根窗模块中 X^(8/11)≤H^(24/11) 是实际用到的下界。

## 从空目录重建

Windows 需安装 Git、PowerShell 和 Lean 官方工具链管理器 elan；确认 git、elan、lake 在 PATH，或把已有 Lean 4.36.0 的 bin 目录放入 PATH。首次准备需要网络。固定版本来自原工作仓库 HEAD 283c9e5ca7d98c94e61df46e3c8a53bd167f82c1；Mathlib 锁定 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。保留仓库中的 lean-toolchain、lakefile.toml、lake-manifest.json。不要运行 lake update。

解压 ZIP 后进入含本 README 的目录。目标目录 goldbach-work 应为新位置。在 PowerShell 中执行：

~~~~powershell
git clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git goldbach-work
git -C goldbach-work checkout --detach 283c9e5ca7d98c94e61df46e3c8a53bd167f82c1
elan toolchain install leanprover/lean4:v4.36.0
& './tools/重建.ps1' -Repo './goldbach-work'
~~~~

脚本先核对 Git 与 Lean 版本，复制包中的研究模块，遇到同名异文会停止。它在 lean/ 下执行 lake exe cache get，构建四个上游模块，随后按依赖次序逐个输出 .olean。看到最后一个 ResearchArchive 编译完成且脚本正常返回，即已检查全部 16 个研究模块。重装只做研究复现，无需 GitHub 租约或线上选题。包内不附机器专属的编译缓存、整个 Mathlib 或凭据；首次克隆、下载缓存、编译大型上游模块需要时间。复现指南和脚本在本机做过源文件、依赖顺序和语法检查；未在第二台全新电脑实跑。

## 包内清单

- 数学报告.md：命题、已证区间、式 (2)、平滑宽度冲突、逐文件资产索引。
- lean/WindowChecks/：16 个 Lean 源文件，逐个用途见数学报告末表。独立的 mock 示例未收入。
- reference/冻结命题模板.lean.txt：原领取目标的对照文本，含未完成占位符，不参与构建。
- reference/第二十一轮-逐模扭和与研究台导入.md：早期推导记录；平台状态和未完成的数学步骤以现行指南及数学报告为准。
- reference/第四十五轮-解析组件签名.md、LICENSE-upstream：候选声明与上游仓库许可。
- tools/重建.ps1、tools/预览研究缓存清理.ps1、磁盘清理.md：复现与本机维护。
- SHA256SUMS.txt：除清单自身外每个包内文件的 SHA-256。当前租约、Git 历史、认证信息均留在原电脑。成果包供私下交接；公开分支和 PR 仍遵守原任务的保密约定。
