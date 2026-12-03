
Kalinowski と Leck の定理1（2024年）から、星の3トークングラフについての予想7.2が、すべての整数 $n\ge 3$ で従う。同定の要点は、先行論文の $n$ が星の**葉数**に一致し、定理が**通常の支配数** $\gamma$ を明示的に決定していることである。[先行論文の定理1・§1](https://arxiv.org/html/2311.05327v2#S1)／[掲載誌 DOI](https://doi.org/10.1016/j.dam.2024.05.028)

## 対象

Emmanuel Acosta Troncoso、César Hernández-Cruz、Ana Trujillo-Negrete, *Token graphs of stars*, arXiv:2611.11191v1（2026年11月8日）、§7 Conjecture 7.2 の原文を示す。[予想7.2](https://arxiv.org/html/2611.11191v1#S7)

> For every $n\geq 3$, $\gamma(F_{3}(S_{n}))=\binom{n}{2}-\bigl\lfloor(n+1)^{2}/8\bigr\rfloor$.

## 先行定理を適用する理由

1. 星の中心を $c$、葉集合を $[n]$ と置く。各3トークン配置 $X$ に $\phi(X)=X\setminus\{c\}$ を対応させる。これは $F_3(S_n)$ の頂点集合から $\binom{[n]}2\cup\binom{[n]}3$ への全単射である。逆写像は2元集合にだけ $c$ を加える。
2. 星の辺はすべて $\{c,x\}$（$x\in[n]$）の形をしている。したがってトークン配置が隣接するのは、一方が $\{c\}\cup A$、他方が $A\cup\{x\}$（$|A|=2$, $x\in[n]\setminus A$）のとき、かつそのときに限る。像で書けば、これは2元集合とそれを含む3元集合の間の辺にちょうど一致する。
3. この包含二部グラフが Kalinowski と Leck の $G_{3,2}$ である。先行論文の範囲 $1\le k<l\le n$ に $(l,k)=(3,2)$ を入れると $n\ge3$ となる。グラフ同型 $\phi$ は閉近傍を閉近傍に移すので、両グラフの支配数は等しい。[星の論文 §3.1](https://arxiv.org/html/2611.11191v1#S3.SS1)／[先行論文 §1 の定義](https://arxiv.org/html/2311.05327v2#S1)
4. 先行論文の定理1は $i(G_{3,2})=\gamma(G_{3,2})=\binom n2-\lfloor(n+1)^2/8\rfloor$ と述べる。ここで $i$ は独立支配数、$\gamma$ は支配集合全体での最小サイズである。後者の等式を移せば予想7.2そのものを得る。[Thomas Kalinowski and Uwe Leck, *Independent domination in the graph defined by two consecutive levels of the n-cube*, Discrete Applied Mathematics **357** (2024), 161–172, 定理1とその証明](https://arxiv.org/html/2311.05327v2#S2)

## 検証範囲と停止理由

星の論文の §4.4 は、定理4.9で全 $n\ge3$ の上界を証明し、整数計画の値として $n=3,\ldots,10$ に対し順に $1,3,6,9,13,18,24,30$ を報告している。先行定理はこの範囲を含む全 $n\ge3$ を扱い、探索候補の $n=11,12,13$ にもそれぞれ $37,45,54$ を与える。後の3値は定理への代入値である。依頼の停止条件に従い、整数計画の独立再現と反例探索は行っていない。[星の論文 §4.4](https://arxiv.org/html/2611.11191v1#S4.SS4)／[先行論文の定理1](https://arxiv.org/html/2311.05327v2#S1)

先行確認では、arXiv 原文・版履歴、著者の関連論文、指定の GitHub 目録、Web 検索を照合した。引用索引から被引用一覧の全件は取得できなかった。対象の判定は、所在を確認した先行定理と上の同型だけで確定する。調査先と再確認手順は [SETUP.md](SETUP.md) に記した。
