# 常数中心的奇偶渐近与无穷次下降

[全权重分类](02-flat.md) · [有理包围](flat_limit.py) · [复核记录](verification/flat_limit.txt)

记 $T_P(K)=\inf\{z:\Gamma^0_{P,K}(z)<D(P,z,K)\}$。以下只讨论中心计数不含权重的有限串。$P=3,4,5$ 时，充分大的 $K$ 均由方向 III、$p=5,k=K,n=2K+2$ 决定。每个其他固定 $P$ 的 $T_P(K)$ 最终都是正无穷。

**定理。** 取 $e=0$ 表示 $K$ 奇，$e=1$ 表示 $K$ 偶。则
$$
 T_P(K)=\lambda_P K^2+c_{P,e}K+O(1).
$$

| $P$ | $\lambda_P$ | $c_{P,0}$ | $c_{P,1}$ | 从奇数到下一偶数的差除以 $K$ 的极限 |
|---:|---:|---:|---:|---:|
| 3 | 9.280116151 | 305.545200818 | 228.366205115 | $-58.618763401$ |
| 4 | 2.354617922 | 20.061176462 | 17.570627994 | $2.218687376$ |
| 5 | 1.888543977 | 12.739249626 | 11.927358202 | $2.965196530$ |

特别地，$P=3$ 时，每个充分大的奇数 $K$ 都有 $T_3(K+1)<T_3(K)$，从偶数到下一奇数则严格上升。$P=4,5$ 时最终每一步都严格上升。不能把这个结论直接套给无常数中心限制的全局端点。

**证明。** 令 $k=K,\ z=\lambda k^2,\ j=k+e,\ a=P/(2\sqrt\lambda),\ R=1/\sinh^2 a$。写 $V$ 为[前篇](02-flat.md)的 $V_{5,k}$。由三个二项式计数直接展开，
$$
 V/k=\tfrac56-\lambda/2+k^{-1}(\tfrac76+11\lambda/4)+O(k^{-2}).
$$
令 $s=\operatorname{arsinh}(a/k)$。由二阶递推两根为 $\sqrt z e^s,-\sqrt z e^{-s}$，奇数 $j$ 有 $C_j(P,z)/z^{j/2}=\sinh((j+1)s)/\cosh s$。于是
$$
 O_j(P,z)/k=-R+
 k^{-1}\{1-eR+2(e+1)aR\coth a\}+O(k^{-2}).
$$
两展开在 $\lambda$ 的正紧区间一致。因 $R>0$，交点附近 $D$ 取奇数分支。

令 $\lambda_P$ 为 $f(\lambda)=5/6-\lambda/2+R$ 的唯一正根。事实上
$$
 \frac{dR}{d\lambda}=\frac{aR\coth a}{\lambda}
 =\frac4{P^2}\frac{a^3\cosh a}{\sinh^3 a}<\frac4{P^2}<\frac12 .
$$
中间的严格不等式由 $3\log(\sinh a/a)-\log\cosh a>0$ 得到。其导数符号与 $a(3+2\sinh^2 a)-3\sinh a\cosh a$ 相同，后者从零开始，导数为 $4\sinh a(a\cosh a-\sinh a)>0$。因 $f(0+)=5/6$，且导数有严格负的上界，正根存在且为单根。

在根处取 $a,R$，由隐函数定理和[前篇的单交点结论](02-flat.md)得
$$
 c_{P,e}=\frac{1/6+11\lambda_P/4+eR-2(e+1)a R\coth a}
                   {1/2-aR\coth a/\lambda_P}.
$$
这里固定奇偶后，$k^{-1}=0$ 处的解析性来自 $\operatorname{arsinh}(a/k)/(1/k)$ 的可去奇点。奇到偶的一步差除以 $K$ 的极限是 $2\lambda_P+c_{P,1}-c_{P,0}$，反向是 $2\lambda_P+c_{P,0}-c_{P,1}>0$。表中符号由 [flat_limit.py](flat_limit.py) 在 $a\in[1/4,2]$ 上二分 75 次，以 $\exp(2a)$ 的有理 Taylor 余项核实。输出的有理区间宽度为 $10^{-12}$。
