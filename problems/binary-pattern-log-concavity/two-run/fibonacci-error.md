# 永久换列公式的显式误差界

本页证明[整数公式](fibonacci-rows.md)中使用的式 (4)、(5)。沿用该文的符号。所有估计都在 $k\ge200$ 下给出，保留较宽的系数便于独立核查。写
$$
\varepsilon=|\theta|^{k+3},\qquad c=2+1/\sqrt5,\qquad 2<c<3.
$$
基本界
$$
10^{22} k^{21}\varepsilon < 10^{22}k^{21}(2/5)^{k+3}<1 \tag{A}
$$
在 200 处可直接交叉相乘核实，随后逐步缩小，因为相邻比不超过 $(2/5)(201/200)^{21}<1$。

## 1. 解析半径与尾项

对 $k-1\le j\le k+3$，$T_j+\ell\le 2j+1\le3k$，$j\le2k$。在复圆盘 $|x|\le1/(50 k^2)$ 上，
$$
|P_j(x)-1|\le e^{6k^2|x|}-1<1/4 .
$$
例如用 $e^t\le1/(1-t)$ 即足够。又由主文 (3) 得 $0<R_j\le2$（$|y_j|\le3\varepsilon$）。所以 $|\mathcal G_j|\le16k$ 对 $j=k,k+1,k+2$ 成立，任取两者之差的模不超过 $32k$。由 Cauchy 系数估计，这些函数的 $x^i$ 系数绝对值均不超过 $32k(50k^2)^i$。

下文取 $0\le x\le1/(10^6 k^5)$。令 $t=50k^2 x<1/10$。从二次项起的导数尾和至多
$$
32k(50k^2)\sum_{i\ge2} i t^{i-1}\le 320000 k^5x\le0.32 .
$$
此外二次项系数不超过 $80000 k^5$，三次及以上的函数余项绝对值不超过 $8\cdot10^6 k^7 x^3$。

## 2. 一次项和二次项

在上述范围内，
$$
|t_j|\le6\varepsilon,\quad |t_j-y_j|\le18\varepsilon^2,\quad
|R_j-1|\le60\varepsilon,\quad
|R_j-1-5y_j|\le540\varepsilon^2 .
$$
这是对 $t_j=y_j/(1-y_j)$ 及 $R_j=1+5y_j/(1-y_j)^2$ 使用几何级数。由 $j,m\le2k$ 和 (3)，
$$
\begin{aligned}
|\mu_j-\mu_j^0|&\le12k\varepsilon,& |V_j-V_j^0|&\le16 k^2\varepsilon,\\
|X_j-X_j^0|&\le24k^2\varepsilon,&
|X_j-X_j^0-j(j+3)y_j/\sqrt5|&\le72 k^2\varepsilon^2,\\
|Y_j-Y_j^0|&\le110 k^4\varepsilon,&
|Y_j^0|&\le14k^3 .
\end{aligned}
$$
最后一行将 $|\mu_j|,|\mu_j^0|,|V_j^0|\le2k$ 代入主文公式即可。特别地，$|\mu_j^2-(\mu_j^0)^2|\le48k^2\varepsilon$。

做二阶中心差分最多将每个误差放大 4 倍。于是 $j=k,k+1,k+2$ 时，
$$
|U_j-jc|\le 2k(180+192k^2)\varepsilon <0.01 .
$$
结合第 1 节导数尾和，$\mathcal G_k'<4k$，而 $(\mathcal G_{k+h}-\mathcal G_k)'\ge hc-0.02-0.32>1$ 对 $h=1,2$ 成立。这证明主文 (4)。

以下取偶数 $k$，$y=y_k$。由主文 (2)、(3) 有下列绝对界。
$$
\begin{array}{c|c}
\text{量}&\text{绝对值上界}\\ \hline
a-c &10^4 k^3\varepsilon\\
a-c-Fy &10^5 k^3\varepsilon^2\\
b-G &10^5 k^5\varepsilon\\
\delta-Dy-Ey^2 &10^4 k\varepsilon^3
\end{array} \tag{B}
$$
逐行可按下面步骤复核。

* 第一行将两个 $U_j$ 的偏差相加。
* 第二行用 $\nabla^2 X_j=c+e_j y_j+\text{误差}$，其中误差至多 $288k^2\varepsilon^2$。乘 $R_j$ 时保留一次项，二次以上的误差上界为 $(3\cdot540+288k^2+60\cdot96k^2)\varepsilon^2$。再乘 $j$，对两列求和。
* 第三行用 $|\nabla^2Y_j^0|\le56 k^3$、$|\nabla^2X_j|\le4$。除去外面的因子 $j$ 后，误差至多
  $(60(56k^3+5)+2(440k^4+336k^2))\varepsilon$。
* 第四行对 $\delta=5((k+1)\theta y/(1-\theta y)^2-ky/(1-y)^2)$ 用 $|(1-u)^{-2}-1-2u|\le8|u|^2$（$|u|\le1/4$）。

还有 $5k\le|D|\le15k,\ |E|\le30k,\ |F|\le2\cdot10^4 k^3$，末项由 $|\theta^{-1}|<3$ 代入 $e_j$ 的定义即得。因此
$$
4k\varepsilon<\delta<20k\varepsilon<1/(2\cdot10^{10}k^5),\qquad a>1.
$$

## 3. 把小根倒过来

令 $R=1/x_*$，其中 $0<x_*<\delta$ 为主文第 3 节的唯一小根。有
$$
\delta=a x_*+ b x_*^2+ r,\qquad |b|\le80000 k^5,\quad |r|\le8\cdot10^6 k^7 x_*^3.
$$
于是
$$
\left|\frac{x_*}{\delta}-\frac1a\right|\le10^5 k^5\delta,\quad
\left|R-\frac a\delta-\frac ba\right|
\le |b|\cdot10^5 k^5\delta+8\cdot10^6 k^7\delta
< 2\cdot10^{11} k^{11}\varepsilon .
$$
这里第二式使用 $R=a/\delta+bx_*/\delta+r/(x_*\delta)$。

由 (B) 与 $|b|$ 的上界，
$$
\left|b/a-G/c\right|\le |b|\frac{|c-a|}{ac}+\frac{|b-G|}{c}
<10^9 k^8\varepsilon .
$$
再令 $M=F/D-cE/D^2$，于是 $|M|\le5000 k^2$。
$$
\left|a-\delta\left(\frac{c}{Dy}+M\right)\right|
\le |a-c-Fy|+|EMy^2|+
|\delta-Dy-Ey^2|\left(\frac{c}{|Dy|}+|M|\right).
$$
由 (A)、(B) 右端小于 $10^6 k^3\varepsilon^2$。除以 $\delta$ 并合并三项误差，即得主文 (5)。
