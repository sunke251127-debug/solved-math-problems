# 主根和次根的模接近时，分开平均铺砖和长度

2026-12-20 · [高列中的参数](03-single-high.md) · [有理数证书](recovery_bounds.py)

设 $p\ge381288,\ k\ge240,\ 400\le\lambda=z/p^2\le10^4 k$，使用[反演参数](03-window-high.md)的记号。$t\ge0.35$ 满足
$$
 H(N+1)=rM+m-c_0,\quad N=n-\epsilon,\quad H=t/p,\quad
 c_0=7/4+\min(5/4,3H),\qquad m=s+1-r.
$$
本页使用
$$
 x=e^{-H},\quad G_0=H/(1-x),\quad g=G_0-H,\quad
 \alpha=t/(\exp(t)-1),\quad\eta=\alpha(t+\alpha),\quad b=t/2-G_0+\alpha,
$$
$$
 e=(1+4\lambda\eta/g^2)^{-1/2},\qquad M=G_0+t/2-be,\qquad y=re.
$$
字母 $e$ 在以上记号中是实参数。以下把自然指数尽量写成 $\exp$。

**命题。** 若 $re\le4$ 或 $re^2\le1/16$，则 $G>D_{115}(\lambda)$。

## 1　参数和负二项核

两种情况下都有 $e\le1/60,\ re^2\le1/15$，故
$$
 \eta/g^2\ge (1-1/3600)\,15/40000.
$$
而 $\eta/g^2$ 在 $t\ge3$ 严格递减，见[反演参数第 2 节](03-window-high.md)。代 $t=13.1$ 已严格小于右侧，所以 $t<13.1,\ H<0.000035$。以下 $s\ge240$。

记 $L=x/(1-x),\ U=x+\cdots+x^p$，铺砖多项式 $W_0=1,\ W_1=U,\ W_{i+2}=U W_{i+1}+zx^p W_i$，并记 $W_{-1}=0$。三行的生成式分别为
$$
 [x^{N+1}]L^{s+j+1}(W_{r+j}+\epsilon W_{r+j-1}),\qquad j=-1,0,1.
$$
在实点 $x$ 倾斜后，去掉各行共同因子 $x^{-(N+1)}$。取定一份铺砖的长度为 $d$，令 $w=H(N+1-d)$，则由 $L^{s+1}$ 贡献的归一概率为
$$
 h_s(w)=\binom{w/H-1}s x^{w/H-1-s}(1-x)^{s+1}
$$
（$w\le sH$ 取零）。将下降幂公式延拓到 $w>sH$ 的实数。其峰值 $m_s$ 对应的点 $w_s$ 唯一，且
$$
 \sum_{i=1}^s\frac1{w_s-iH}=1,\qquad sG_0\le w_s\le sG_0+H .
$$
后者用等距右、左端点和夹住 $\int_0^s(w-Hv)^{-1}dv$。

对 $s\ge239$，
$$
 \frac{h_s(w)}{m_s}\ge1-\frac{1.23(w-w_s)^2}{2s}.                \tag{1}
$$
只须考虑右边为正，此时 $|w-w_s|<0.083s$，沿线段有 $-(\log h_s)''\le1/(s(g-0.083)^2)<1.23/s$。积分并用 $\exp(-a)\ge1-a$ 即可。因为 $|w_{s\pm1}-w_s|\le G_0+H<1.001$，在 $w_s$ 对两邻行用 (1)，并将三个同点概率的二项式比取出，得
$$
 \frac{m_{s-1}m_{s+1}}{m_s^2}
 \le \frac{s}{(s+1)(1-0.62/(s-1))^2}<1.0012.                   \tag{2}
$$

## 2　随机铺砖的两个矩

在无前缀的 $W_r$ 中按质量抽取一项，令 $q$ 是单格数，$\mu=\mathbb E q$。有
$$
 |\mu-y|\le1+e,\qquad \operatorname{Var} q\le2\mu .
$$
事实上写 $\sigma=\operatorname{arctanh}e$，$U=2\sqrt{zx^p}\sinh\sigma$。解递推得 $W_r/(zx^p)^{r/2}$ 等于 $\cosh((r+1)\sigma)/\cosh\sigma$（$r$ 偶）或 $\sinh((r+1)\sigma)/\cosh\sigma$（$r$ 奇）。保持 $zx^p$ 不动取 $U$ 的对数导数，即
$$
 \mu=(r+1)e\,\{\tanh\ \text{或}\ \coth\}((r+1)\sigma)-e^2.
$$
利用 $1-\tanh a\le\coth a-1\le1/a$ 与 $\sigma\ge e$ 得均值界。作为 $U$ 的多项式，递推给出各根 $2\mathrm i\sqrt{zx^p}\cos(h\pi/(r+1)),\ h=1,\ldots,r$，可代入三角递推核对。将共轭根成对相乘，故 $q$ 分布为奇偶位加若干独立 Bernoulli 变量之和的两倍，方差界随即成立。相同双曲公式给出
$$
 \frac{W_{r-1}W_{r+1}}{W_r^2}\le 1+\frac1{(1-e^2)\sinh^2 y}.       \tag{3}
$$

给定 $q$，铺砖长度为 $p(r-q)/2$ 加 $q$ 个独立单格的长度之和，单格选 $i$ 的概率是 $x^i/U$。单格长度乘 $H$ 后均值为 $G_0-\alpha$，方差为 $gG_0-\eta\le1$，由两次对数导数直接计算。故
$$
 \mathbb E[Hd\mid q]=rt/2-bq,\qquad
 \operatorname{Var}(Hd)\le (1+2b^2)\mu.
$$
于是 $|\mathbb E w-w_s|\le0.752+1.017b$，因为偏差为
$G_0+(1-G_0)m-c_0+b(\mu-y)-(w_s-sG_0)$。这里 $b\ge0$ 可由 $t/2+\alpha=(t/2)\coth(t/2)$ 递增且在 $0.35$ 处大于 $1.01$ 得出。

## 3　只需核验 104 个有理数比较

中心忽略前缀项，用 (1) 给出 $\mathbb E h_s(w)\ge m_s(1-E)$，其中可取
$$
 E=\frac{1.23}{478}\left[(0.752+1.017b)^2+(1+2b^2)5.017\right].
$$
确实 $s\ge r-1,\ r\ge\max(240,15y^2)$，当 $y\ge4$，$(y+1.017)/(15y^2-1)$ 递减。两邻行只用最大概率和 $W_i+\epsilon W_{i-1}\le(1+1/U)W_i$。因 $U=pg/(t+\alpha)>29000$，由 (2)、(3) 有
$$
 R\le C\left(1+\frac{1.001}{\sinh^2 y}\right),\qquad
 C=\frac{1.0015}{(1-E)^2}.
$$

令 $L_0=0.9996/(4\eta)$，则 $\lambda\ge L_0 r^2/y^2$。目标为 $R<1+c(\lambda)\lambda/(k+1)$，$c$ 如[长串与低列](03-recovery-finite.md)，正且递增。$y\ge4$ 时以上 $R$ 的上界递减，右边用 $r=15y^2$ 的下界递增，故只需检查到 $y=4$。置 $Y=y^2$，分为 $[0,4]$、$[4,16]$，每段右端写成 $Y_1$。由 $\sinh y\ge y(1+Y/6)$ 及 $k\le r$，充分条件为
$$
 (C-1)Y+\frac{1.001C}{(1+Y/6)^2}
 < c\left(\left\lfloor\frac{57600 L_0}{Y_1}\right\rfloor\right)
 \frac{57600 L_0}{241}.
$$
左边凸，只查两端。将 $[0.35,13.1]$ 按步长 $1/2$ 分成 26 段，在左端下估 $L_0$，右端上估 $b$，并检查 $E<1$。两处只需 $\exp$ 的下界，采用至 400 阶的正项 Taylor 和。[有理数程序](recovery_bounds.py)用整数递推计算 $c$。[核验记录](verification/recovery_bounds.txt)给出右侧除左侧之比均大于 $1.053796$。
