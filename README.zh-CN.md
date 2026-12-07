<a name="数学问题与证明"></a>

# 二进制串模式计数的最优统一常数是 8/9（Ronova 定理）

[English](README.md) · **简体中文**

在长度为 $n\ge1$、以 1 结尾的二进制串中，记模式 10 和 011 合计恰好出现 $k$ 次的串数为 $b_{n,k}$，允许重叠。令 $d_n=\lfloor(2n-2)/3\rfloor$。

**定理。** 对给定实数 $C$，下式对所有 $n\ge1$ 和 $1\le k\le d_n$ 成立，当且仅当 $C\le8/9$。

```math
b_{n,k}^{\,2}-b_{n,k-1}b_{n,k+1}>\frac{C}{k+1}\,b_{n,k}^{\,2}.
```

最佳统一常数为 $8/9$。决定常数的是 $k=1$ 这一列，其中相对差的两倍随 $n\to\infty$ 趋于 $8/9$。正支撑恰为 $0\le k\le d_n$，普通对数凹不等式在 $k\ge1$ 中恰在 $k>d_n$ 时取等号。[中文主定理与证明](problems/binary-pattern-log-concavity/main-theorem.md) · [最优统一常数的 Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/Optimal.lean) · [English proof](problems/binary-pattern-log-concavity/proof.en.md)

**原猜想的推论。** 由 Elizalde、Rivera Jr. 和 Zhuang 的保统计量双射，同时避免 123 和 132 的排列按大下降数计数时也满足上述下界。取其弱不等式，就得到猜想 4.6 对这一等价类要求的普通对数凹性。[原论文，引理 3.6、定理 3.8 和猜想 4.6](https://doi.org/10.1007/s00026-026-00805-1)

## 已有结果

2026 年 12 月 1 日，FlareZ123/sniper 给出了正支撑及其内部严格对数凹性的证明。其固定下标的系数渐近式也可推出 $k=1$ 时上述极限为 $8/9$，从而排除所有更大的常数。本仓库证明 $C=8/9$ 在全部长度和正支撑的每个正下标上都满足严格不等式。[在先的严格对数凹证明](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [端点渐近式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md)

[复算说明与整数验证](problems/binary-pattern-log-concavity/README.md) · [引用信息](CITATION.cff)

随便让AI做的，AI说通过Lean验证后就交了，如果有错误还请多多指正，定理的命名纯粹瞎命名的，不要骂我ヽ(*≧ω≦)ﾉ。
