# 六位三元单编辑纠错码的最大大小

[English](README.md) · **简体中文**

**定理。** 在所有由六位三元串组成、两两 Levenshtein 距离至少为 3 的码中，码字数的最大值是 **35**。单个符号的一次插入、删除或替换各计一步。Lean 定理 `EditCode.maximum_thirty_five` 同时断言存在一个 35 词合法码，并且每个合法码至多有 35 个词。[距离和合法码定义](Lean/EditCode/Model.lean) · [最终定理](Lean/Exact.lean)

## 用普通 CPU 独立复算

从发布标签克隆即可取得复算对应的源码。下面的命令使用 Python 3.9 或以上版本，部分系统需要将 `python` 写作 `python3`。完整穷举还需要支持 C++17 的 `g++`，并要求可以在命令行调用它。

```sh
git clone --depth 1 --branch v0.5.0 https://github.com/sunke251127-debug/solved-math-problems.git
cd solved-math-problems/problems/ternary-edit-code
python verify_full.py --witness-only
python verify_full.py --workers 4
```

带 `--witness-only` 的命令验证两份构造，每份都计算全部 595 对码字的编辑距离。带 `--workers 4` 的命令在临时目录重新编译两个 C++ 程序，排除全部 36 词码。取得源码后该路线可离线运行，无需下载证书或安装 Lean。成功时最后一行是 `All cases passed. E_3(6,3) = 35.`。[独立复算程序](verify_full.py) · [首位组搜索](prefix.cpp) · [首末矩阵搜索](symmetry_balanced.cpp)

## 从源码重建 Lean 证明

安装 [elan](https://github.com/leanprover/elan) 并使用 Python 3.11 或以上版本。本项目固定使用 Lean 4.28.0 及其标准库。在题目目录运行

```sh
cd Lean
python gpu/install_certificates.py
python reproduce.py
```

第一条 Python 命令下载 467,735,888 字节的证书包，先校验 SHA-256 再解压。离线机器也可运行 `python gpu/install_certificates.py /path/to/archive.zip` 读取已下载的文件。哈希值为 `bbd592fd0c5171eecbad4efb4feeaee5a5b9cb87ad9a0b0029ed80ef7957ffde`。首次完整形式化复算请预留数小时，中断后保留 `.lake` 目录，重跑命令即可复用已经编译的模块。[下载证书 ZIP](https://github.com/sunke251127-debug/solved-math-problems/releases/download/v0.5.0/ternary-edit6-matrix-certificates-v1.zip) · [形式化复算入口](Lean/reproduce.py)

最终审计重新导入 `Exact`，打印 `EditCode.maximum_thirty_five` 的类型和公理依赖。预期清单为 `propext`、`Classical.choice`、`Quot.sound`、`Lean.ofReduceBool`、`Lean.trustCompiler`。后两项来自 Lean 对有限计算使用的原生求值。CUDA 生成搜索树，本机 Lean 会重新计算每个节点的候选集合、检查所有必要子分支，并核对证书恰好用完。[Lean 证书检查器](Lean/EditCode/GPUCertificate.lean) · [从分片到矩阵结论](Lean/EditCode/GPUReplay.lean)

## 证明思路

英文证明列出了各类首位组和矩阵轨道的完整计数，可用于逐项对照复算输出。[证明与枚举计数](proof.en.md)

1. **构造 35 个码字。** 第一组取自 Abraham Yeung 公开的 39 词变长码中的全部六位串，第二组由本项目搜索得到。在距离 3、4、5、6 上，两组的码字对数分别为 (268, 221, 80, 26) 和 (270, 207, 97, 21)。[第一组码字](local_seed35.txt) · [Yeung 的原始数据](https://abrahamyeung.com/edit-codes/codes/editvar3_n6_d3_size39.txt) · [第二组码字](prefix35.txt)
2. **证明首末符号都必须均衡。** 任何更大的码都含 36 词子码。按首符号分成三组，去掉同组词的公共首符号保持编辑距离。枚举五位码并验证可能的补全，可排除任一首位组含 13 词或更多的情形。仅大小为 13 的带标号五位码就有 821,520 个。因此三个组恰好各有 12 个词。反转全部码字，对末符号也成立。[两个大首位组的形式化排除](Lean/Double13Replay/Pair.lean)
3. **排除均衡情形。** 用一个 $3\times3$ 矩阵记录首符号与末符号的联合计数，每行每列之和均为 12。同格的词去掉两个固定端点后构成四位码，故每格至多 7 词。共有 1,216 个候选矩阵，在统一置换三个符号及反转作用下分为 188 个轨道。独立 CPU 算法遍历这些轨道。Lean 使用额外的归约，并将全 4 矩阵按锚点分片，最终由 123 个矩阵任务合成 `MatrixReplay.noBalanced36`。[矩阵任务与覆盖证明](Lean/EditCode/MatrixJobs.lean)

原计算已有 16 个矩阵任务取得证明，其余 107 个由 A100 生成证书，共 1,322,212,545 个树节点。发布包另附 J054 的对照运行，合计 108 份证书。有 A100 和 CUDA 12.8 的读者可在 `Lean/gpu` 目录单独重跑 J057。完整的本地验证只需要 CPU。[CUDA 源码](Lean/gpu/matrix_gpu.cu) · [搜索输入](Lean/gpu/jobs.txt)

```sh
nvcc -std=c++17 -O3 -arch=sm_80 matrix_gpu.cu -o matrix_gpu
./matrix_gpu jobs.txt J057 J057.bin
```

Sheridan Houghten 的公开表把这组参数列为 35–36。[定长三元编辑码表](https://www.cosc.brocku.ca/~shoughten/ternaryedit.html)

本题的 GitHub 工作流默认做独立 CPU 全量穷举，并用 Lean 检查两份构造和一个真实矩阵分片 J057。要重建完整形式化定理，可以在 **Run workflow** 中勾选 **Rebuild the complete Lean theorem and audit its axioms**。本地也可以用 `python reproduce.py --smoke` 运行较短的 Lean 检查。[GitHub Actions](https://github.com/sunke251127-debug/solved-math-problems/actions/workflows/ternary-edit-code.yml)
