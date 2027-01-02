# 从起点 5 起的双区间定理

2026-12-21 · [猜想与范围](07-overview.md) · [短串归约](23-belt.md) · [整系数](24-support.md) · [积分](24-arc.md) · [误差预算](24-error.md)

[后续的全参数证明](25-axis.md)已处理本页分解中的 $\mathcal S_4$。

## 1　结论

令最低模式参数为 $P$、最低得分为 $K$，均取正整数。[四方向](03-window-full.md)上所有有限正中心的间隙下确界为 $\Gamma_{P,K}(z)$，固定列上界为 $D=D(P,z,K)$。沿用[较长模式子族](16-offset.md)的 $E_+$ 及长串上限 $W$。公式成立集
$$
                   E(P,K)=\{z\ge0:\Gamma_{P,K}(z)=D\}
$$
在 **所有 $P\ge5$ 和所有 $K$** 下至多由两个闭区间组成，包含无界区间和单点的可能。

连同[起点 1](15-axis.md)和[大截断](13-axis.md)，对一般猜想只须考虑[小参数表](07-small.md)以外的 $2\le P\le4,\ K<10^{18}$。对这部分，存在 $0<B\le W$ 使
$$
            E(P,K)=[0,B]\cap E_+(P,K)\cap \mathcal S_4,              \tag{1}
$$
其中 $\mathcal S_4$ 要求以下有限正中心均满足 $G\ge D$。每个权重都用自己的[未平移半径](23-belt.md)判定 $H$。
$$
 \begin{gathered}
 p=4,\quad k\ge R=\max(192,K),\quad \ell=n-r-s\ge46,\quad H>2,\\
                 12<z/16<R^2/4,\quad z/P^2<k^2/24 .
 \end{gathered}
$$
此处 $B$ 与 $E_+$ 独立定义，未声称它就是首段的终点。

## 2　证明

从[短串归约](23-belt.md)第 6 节出发，取表外 $2\le P\le24,\ K<10^{18}$。已经有一个含零初段 $[0,B]$，与 $E_+$ 取交之后只须判断有限中心的短串条件。邻列有零时直接严格。实际 $3\le p\le24$ 统一由[支撑页](24-support.md)排除 $\ell\le45$ 并提高 $p\le7$ 的权重界。对 $p=3$ 或 $5\le p\le24$，余下 $\ell\ge46$ 的比较由[三行实积分](24-arc.md)及[误差预算](24-error.md)给出 $G>D$。因此所有条件中只有 $p=4$ 尚须加入，正是 (1)。

若 $5\le P\le24$，实际 $p=4$ 不存在，所以成立集恰为 $[0,B]\cap E_+$。根据[子族定理](16-offset.md)，$E_+$ 在 $[0,W]$ 内或者全覆盖，或者仅失去一个开区间，故所求交集至多两段。小参数表内直接用原结论。$K\ge10^{18}$ 或 $P\ge25$ 时分别用[大截断定理](13-axis.md)和[较大起点定理](22-axis.md)。这证明第 1 节。

## 3　复算

~~~text
python -B -E -S -X utf8 verify.py --flint-dir PATH --processes 4 two-cone
~~~

PATH 指向装有 python-flint 的目录。[有理数界](verification/two_cone_limits.txt)与[整系数](verification/two_support.txt)分别用有理运算和整数多项式。[浮点区间](verification/two_cone.txt)在 42 个分区上使用 24,825 个末盒、8,526,315 个频率子区间。参数覆盖 $0\le h\le.72$（$p=3$）或 $0\le h\le.41$（其余），包括实际得分趋于无穷的情形。没有新增 Lean 形式化。
