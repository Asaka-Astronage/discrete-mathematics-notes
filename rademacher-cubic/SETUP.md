# 対象と原著の照合


独立一様な符号を $\varepsilon_i$ とし、任意の整数 $n\ge1$、任意の実単位ベクトル $a$ に対し、
$$
F(a):=\mathbb E\big|\textstyle\sum_i a_i\varepsilon_i\big|^3
\ \le\ M_n-C\Delta_n(a),\qquad
M_n=\mathbb E\big|n^{-1/2}\textstyle\sum_{i=1}^n\varepsilon_i\big|^3,\quad
C=5\sqrt3-6\sqrt2 .
$$
§6.1 の (42)–(43) より $q=\sum_i a_i^4$, $\Delta_n(a)=\sum_i(a_i^2-1/n)^2=q-1/n$。従って平方座標が平坦な場合は等号。零座標も次元 $n$ に数える。Remark 6.5 と定理 1.4 では全次元で $3(5\sqrt2-7)/16\ge1/100$ を証明している。Lemma 6.4 は $n=3$ 全体で $C$ を証明している。§6 に $n\ge4$ の数値全探索範囲の記載は見出さなかった。

## 先行の照合

- arXiv 本文の §6.4・§7 は最適定数を未決とする。番号、完全題名、著者名の組、`Conjecture 6.6`, `third moment sharp stability constant`, `proof counterexample`、arXiv 限定で元記事を除く検索、GitHub 限定検索で照合。関連する Fang–Wang の 2608.27908 は一次絶対モーメントの下界が主題である。[原著](https://arxiv.org/html/2608.17802v1#S6.SS4)・[Fang–Wang](https://arxiv.org/abs/2608.27908)
- 指定 raw 目録の取得版（655 表示行）で `Peigan Gao`, `Jian Qian`, `Fourth-Moment Geometry`, `2608.17802`, `Rademacher` はすべて該当なし。GitHub の issue 検索は全体の完全番号、および指定リポジトリ内の題名語・筆頭著者名の各検索で該当なし。コード検索でも根号表記と Rademacher の組で該当なし。[指定目録](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md)・[Issues](https://github.com/1337isnot1337/solved-conjectures/issues)
- GitHub コードの論文番号検索から、実際に原論文を引用する後続として Marco Aymone, Samuel Figueredo, Siddharth Iyer, Christian Táfula, *Quantitative linear independence for square roots*, arXiv:2609.14161v2 を特定した。v2 の序論と文献 [5] を確認し、同程度の重みの Rademacher 和に関する参照であり、この最適定数の証明や反例は見出さなかった。別の公開ノートは原論文 §4.4 の Laplace 評価を使う。[被引用論文 v2](https://arxiv.org/html/2609.14161v2)・[公開ノート §20](https://github.com/rom1504/math/blob/e2795031b5a35300d5c82613125c3bf9f3bd2b16/artifacts/paper_bernoulli_2026_09_17.md)
- GitHub の公開再検査は元論文の既述定理を対象とする。(57) の解決を記したものは今回の照合では見出さなかった。Google Scholar、Semantic Scholar API、OpenAlex DOI エンドポイントの直接取得では引用一覧が得られず、被引用件数と網羅性は未確認。[再検査スクリプト](https://github.com/mrconter1/vibemathed/blob/main/scripts/check_rademacher.py)・[Scholar 照合先](https://scholar.google.com/scholar_lookup?arxiv_id=2608.17802)

## 著者の範囲の再現

独立な実装 `reproduce.py` は 8 符号を直接加算する。二つの符号領域の多項式恒等式（各変数の次数 4 以下）は 5 点ずつの直積で、一変数の微分後の二つの恒等式（次数 5 以下）は 6 点で厳密に照合した。次数を超える個数の点での一致により、これらの恒等式は全実数で成立する。最大成分 64 以下、非負・降順・最大公約数 1 の 38,983 個の整数三つ組を正規化し、各場合の公式と (57) を照合した。根号は整数平方根で外向きに挟んだ。等号例では $M_3=5\sqrt3/6$, $F((1,1,0)/\sqrt2)=\sqrt2$, $\Delta_3=1/6$ の根号係数を有理数で照合した。

有限格子とは別に、全実ベクトルについて Lemma 6.4 の還元を次のように再計算した。$a\ge b\ge c\ge0$, $a^2+b^2+c^2=1$ とおく。目標は $F+Cq\le\sqrt2+C/2$。以下では $0<C<1/5$ を使う（スクリプトでも根号区間で検査）。

1. $a\ge b+c$ のとき、符号平均は $a(3-2a^2)$。$t=a^2\ge1/2$ とおけば $q\le t^2+(1-t)^2$。上界の微分は $(2t-1)(2C-3/(2\sqrt t))\le0$ で、$t=1/2$ で目標値をとる。
2. $a\le b+c$ のとき $s=a+b+c,\ r=abc$ とおく。符号平均は $(s^3-12r)/2$、$q=1-(s^2-1)^2/2+4sr$。$F+Cq$ の $r$ の係数は $4Cs-6<0$。固定した $s$ に対し $bc=a^2-sa+(s^2-1)/2$ なので、$r$ の $a$ 微分は $(a-b)(a-c)\ge0$。ここで $s\ge\sqrt2$ は $1=\sum a_i^2\le (s/2)\sum a_i$ から従う。$b=(s-a+\sqrt{2(1-a^2)-(s-a)^2})/2$ と $a\ge b$ より $a\ge(2s+\sqrt{6-2s^2})/6$（$a\ge s/3$）。この下端は $a=b$, $c=s-2a\ge0$ で実現する。下端から任意の許容点まで判別式は非負（凹二次式）、順序条件が保たれるので $r$ は下端で最小。
3. 従って $(a,b,c)=(1,1,z)/\sqrt{2+z^2}$, $0\le z\le1$ で十分。$J=F+Cq=(4+3z^2+z^3/2)/(2+z^2)^{3/2}+C(2+z^4)/(2+z^2)^2$。微分すると $J'=z(1-z)[3z\sqrt{2+z^2}-8C(z+1)]/(2+z^2)^3$。角括弧の微分は $6(1+z^2)/\sqrt{2+z^2}-8C>0$。よって最大は端点にあり、$J(0)=J(1)=\sqrt2+C/2$。これで著者の連続な三次元の主張も再現できた。[Lemma 6.4 と付録 B.2](https://arxiv.org/html/2608.17802v1#S6.SS3)

再現用の Python はすべて `python3`。作業ディレクトリで次のように起動する。

```sh
PY=python3
"$PY" -B reproduce.py
```

## 探索と認証の再現

振幅の符号と並べ替えをまとめ、正規化前は整数振幅 $b_i$ を使った。$m$ を非零座標数、$d=\sum b_i^2$, $w=\sum b_i^4$, $H_b=\sum_{\varepsilon\in\{-1,1\}^m}|\sum b_i\varepsilon_i|^3$ とすると $F=2^{-m}H_b\sqrt d/d^2$, $\Delta_n=(nw-d^2)/(nd^2)$。平坦モーメントは $H_n=\sum_j\binom nj|n-2j|^3$ から求めた。`search.py` では $\sqrt d$ を $2^{-96}\lfloor\sqrt{d\,2^{192}}\rfloor$ とそれに $2^{-96}$ を足した数で挟み、正の分母を払って $(M_n-F)/\Delta_n>C$ を整数で検査した。平坦点は等号として別に数える。

二群では、小さい振幅 / 大きい振幅を既約分数 $p/q\in(0,1)$ に取り、指定案の $q\le32$ を $q\le48$ に拡張した。各群の符号和の分布を二項係数でまとめ、各群の本数と零の本数を全通り取る。整数格子全体では部分集合和の度数を再帰的に更新する。乱択・局所探索でも各候補の符号平均と予想定数との比較は厳密である。同一点への再訪は局所探索の試行数に含む。

```sh
PY=python3
"$PY" -B reproduce.py
"$PY" -B search.py two 12 32
"$PY" -B search.py two 36 48
"$PY" -B search.py grid 12 10
"$PY" -B local_search.py 4 5 6 7 8 9 10 11 12 15 16 23 24 31 32 47 48 63 64
```

結果は `two36.log`, `grid12.log`, `local.log`。各行に次元、件数、最も小さい下界（安定商の下界を $10^9$ 倍して切り下げ）、該当する係数を記した。二群は（振幅, 本数）の列、局所探索は零も含む（振幅, 本数）の列で表す。

証明に使う有限計算は次で再現できる。いずれも作業フォルダで順に実行する。必要な小奇数次元の単項式展開と偏極化はそれぞれ独立に実行可能。全 $4\le n\le12$ で同じ単項式検査を走らせた記録が `cones.log`、偏極化の記録が `polar.log` である。

```sh
PY=python3
"$PY" -B audit.py
"$PY" -B scalar_check.py
for n in 5 7 9 11; do "$PY" -B cone_check.py "$n" || exit 1; done
"$PY" -B polar_check.py 5 7 9 11
sh check_lean.sh
```

`audit.py` は有理数表と定数評価に加え、零和の整数摂動について $(T,Z)$ の同時度数を直接畳み込み、展開 (1)、中央層の四次式、各層の六次式を独立に照合する。Lean は既存の frankl_lab の mathlib を読み取り、`-j 1` で走らせる。証明全体のうち機械形式化した範囲は RESULT.md に明記した。
