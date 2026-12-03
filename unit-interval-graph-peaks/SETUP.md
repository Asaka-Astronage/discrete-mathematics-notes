# 対象と再現方法


## 定式化

予想6.8の原文は “The coefficients of $\mathrm{Pnest}_{\mathcal R(n)}(t)$ and $\mathrm{Pnest}_{\mathcal R(n)}^c(t)$ form log-concave sequences for every $n\ge0$.” 依頼文との定義・範囲・量化子の差はない。$n=0$ の多項式は順に $1,0$。$n\ge1$ では長さ $L=n-1$、両端の高さが0の非負歩行を数える。歩幅は $-1,0,+1$。M は全 Motzkin 路、R は高さ0の水平歩を禁じた Riordan 路。$D_h(L)$ を最大高さがちょうど $h$ の個数とすると、補題6.6より次数 $j=h+1$ の係数が $D_h(L)$ である。$n=1$ は両方 $t$、$n=2$ の R は零多項式となる。各 $n$、各族、各 $1\le j<\deg P$ で $a_j^2\ge a_{j-1}a_{j+1}$ を調べる。[§2.1、補題6.6、式 (6.2)–(6.3)、表12、予想6.8](https://arxiv.org/html/2609.38084v1)

## 著者範囲の再現

1. 高さ $0,\ldots,h$ の経路の終点別ベクトルを $e_0$ から1歩ごとに更新する。対角は M ではすべて1、R では高さ0だけ0、上下の副対角は1。長さ $L$ の高さ0成分を $B_h(L)$ とし、$D_h=B_h-B_{h-1}$、$B_{-1}=0$ とする。
2. 独立に、最初の帰還で $UADB$ と分ける式 (6.2)–(6.3) を各高さ上限で評価する。長さ $L>0$ の個数は、$|A|+|B|=L-2$ 上の $B_{h-1}^{M}(|A|)B_h^{X}(|B|)$ の総和である。$X=M$ には水平歩で始まる $B_h^M(L-1)$ も加える。長さ0は上限が非負なら1。最後に上限差を取る。
3. 両実装は $0\le n\le200$ の全係数で一致し、$0\le n\le10$ は表12とも一致した。両族で内部次数はそれぞれ9,900個あり、通常の対数凹性はすべて成立した。
4. 表12はグラフからも直接検算した。各 area sequence を列挙し、§6の隣接 twin 対を持つものを除き、定義3.3の peak-edge の区間が各頂点を何回覆うかを数えた。連結条件は $a_2,\ldots,a_n\ge1$。この計算でも $0\le n\le10$ の全係数が一致した。[§3と§6の定義](https://arxiv.org/html/2609.38084v1)

### 超対数凹性の付記にある差

原文 §2.1 の $d=\deg P$、係数列 $a_0,\ldots,a_d$ を用い、整数で

$$j(d-j)a_j^2\ \ge\ (j+1)(d-j+1)a_{j-1}a_{j+1}$$

を検査した。表中の3係数は次数 $j-1,j,j+1$ の順である。

| 族 | 最初の違反 $(n,j,d)$ | 3係数 |
|---|---|---|
| M | $(80,13,40)$ | 4832052310942300773583813583550450, 2399409478033810179011101086949485, 1067001467927654024856016369062957 |
| R | $(86,14,43)$ | 728831816699944651748709400714677267, 366864668361555005246344343764220571, 166625984239939116404286984311001465 |

原文が挙げる $n=89$ の M、$n=95$ の R でも実際に超対数凹性は破れる。「最初」という部分に差がある。上の証人は通常の不等式を満たす。著者の Mathematica コードは確認しておらず、差の原因は特定していない。[§6.1末尾](https://arxiv.org/html/2609.38084v1#S6.SS1)

## 大きい範囲の整数計算

$T_L(i)=z^{L+i}^L$ は全整数上の自由歩行核で、$T_L(-i)=T_L(i)$、$|i|>L$ なら0。$s=2$ (M) または $s=1$ (R)、$p_h=2h+2+s$ とおくと

$$B_h(L)=\sum_{k\in\mathbb Z}\big[T_L(kp_h)-T_L(kp_h+s)\big].$$

実際、右辺を終点 $y$ までの核に拡張するには各 $T_L$ の引数に $y$ を加える。得られる関数 $K(y)$ は周期 $p_h$ で、$K(-s-y)=-K(y)$ を満たす。そのため $K(h+1)=0$、また M では $K(-1)=0$、R では $K(-1)=-K(0)$。初期値は帯内で $e_0$ であり、自由歩行の1歩漸化式が端でも所要の行列更新を与える。和は有限である。$h=0$ にも同じ境界条件が使える。

$U(i)=T_L(i-s)-2T_L(i)+T_L(i+s)$ とすれば $B_h=T_L(0)-T_L(s)-\sum_{k\ge1}U(kp_h)$。この形で隣接上限の差を取る。連続する $n$ は自由歩行の1歩更新、単独の $n$ は $c_j=z^j^L$ として

$$(j+1)c_{j+1}=(L-j)c_j+(2L-j+1)c_{j-1},\qquad c_{-1}=0,\quad c_0=1$$

を使う。この等式は生成多項式の対数微分から従う。$n\le200$ では両方式の自由歩行核が一致し、反射公式と帯行列の全係数も一致した。

探索には Python の多倍長整数を使う。積の符号比較を速めるため、整数 $x$ の上位50ビット $u$ と落とした桁数 $e$ から $u2^e\le x<(u+1)2^e$ を用いる。中央の平方の下界が両隣の積の上界以上なら合格。それ以外は元の整数の積を比較する。定数係数が0の行の $j=1$ は右辺0である。

## 先行確認

- arXiv の最新版、版履歴、著者別検索を開いた。その後の同じ二著者による arXiv:2610.41502 は sink polynomial と matching polynomial を扱っている。[原論文](https://arxiv.org/abs/2609.38084) ／ [後続の共著論文](https://arxiv.org/abs/2610.41502)
- 論文名、番号、著者名、`peak-nesting`、`reduced`、`Motzkin Riordan`、`exact height`、`log-concavity`、`proof`、`counterexample` を組み合わせて Web と GitHub の issue を検索した。原論文にある Google Scholar、Semantic Scholar、SciX の被引用リンクはいずれも取得できず、完全な被引用一覧は確認できていない。[原論文の被引用リンク](https://arxiv.org/abs/2609.38084#abs)
- 指定の CONTENTS.md で `Alexandersson` には別の問題の項目があり、`Leite`、`peak-nesting`、`Riordan` に一致はなかった。[solved-conjectures の目録](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md)
- GitHub で2件の issue の本文および Davis のコメントを確認した。対象は予想3.14の全グラフ・連結全グラフの超対数凹性。予想6.8の解決を記載したものは確認できなかった。[Omega #25927](https://github.com/the-omega-institute/trureturing/issues/25927) ／ [Davis #183](https://github.com/1337isnot1337/solved-conjectures/issues/183) ／ [#156 の該当コメント](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7058964618)

## 再現

作業フォルダで次を実行する。Python の追加パッケージは不要。ログの所要秒数は実行環境に依存する。

```sh
py=python3
"$py" -B reproduce.py
"$py" -B search.py --cross-check 200
"$py" -B search.py --through 600
"$py" -B search.py --start 601 --through 8192
"$py" -B search.py --start 8193 --through 16000
"$py" -B search.py --rows 20000 25001 32768
"$py" -B stress.py 100000 262145 1000000 1000001
"$py" -B bounds.py
```

上の最初の全数探索3区間は両族合わせて順に179,400件、33,366,840件、94,437,760件の内部次数を含む。$n\le16000$ の全範囲は `"$py" -B search.py --through 16000` でも一括再現できる。大きい単独行と選択高さの検査は証明の有限部分の外側で行った追加探索である。601–8192のログ ／ 8193–16000のログ

`stress.py` は $h$ とその両隣について、反射公式の各項が必要とする三項係数の添字と整数の重みを先に集める。自由歩行の係数を端から中心まで順に生成し、該当する項だけ加算する。このため大きな $n$ でも全係数を保持せず厳密に比較できる。ログに示した差の指標は $10^6 n(D_h^2-D_{h-1}D_{h+1})/(D_{h-1}D_{h+1})$ の整数部分である。選択高さと出力

## 証明の検査

`bounds.py` は正弦・余弦の有理 Taylor 係数からスペクトル和と導関数を区間で囲う。小数は整数比、区間端点は外向きに丸めた2進有理数である。連続パラメータの全領域を覆った実行では R が169個、M が173個の長方形で終了した。フーリエ積分の誤差定数についても、ガウスの絶対モーメントを有理上界に置いて比較する。[証明](PROOF.md) ／ [計算機援用部分](bounds.py)

Lean 用のコマンドは zsh で次の通り。既設の mathlib を読取り専用で参照し、パッケージのビルドは行わない。

```zsh
typeset -a mathlibRoots
mathlibRoots=(../mathlib-project/.lake/packages/*/.lake/build/lib/lean(N))
export LEAN_PATH="${(j.:.)mathlibRoots}"
leanbin=lean
"$leanbin" -j 1 Certificate.lean
"$leanbin" -j 1 SpectrumCheck.lean
```

[Certificate.lean](Certificate.lean) の `reflected_return` は、自由歩行の3項漸化式を使った有限反射和が両族の帯行列の帰着数に一致することを、すべての長さ・上限について証明する。さらに2次小行列式の積の不等式、連続する単位区間の積分の対数凹性への帰着、規格化曲率の代数恒等式、第1固有項の余裕、傾斜付き算術平均から対数凹性への含意を形式化した。[SpectrumCheck.lean](SpectrumCheck.lean) は固定格子、余接の漸化式、二項式による指数関数の上下界を使い、両族でそれぞれ540個の長方形を有理数で再検算した。解析証明全体の形式化は未実施である。

### 有限全数部分の別実装

[verify_finite.cpp](verify_finite.cpp) では、各 $n$ ごとに外縁の係数1から三項係数の全行を作り直し、周期的な正負の像を直接加算して $B_h$ を得る。積の比較にはすべての桁を使う。既設の GMP を使うコマンドは次の通り。Python の検査だけでも同じ有限部分を再現できる。

```sh
mkdir -p .build
TMPDIR="$PWD/.build" /usr/bin/clang++ -std=c++17 -O3 \
  -isystem /opt/homebrew/opt/gmp/include -L/opt/homebrew/opt/gmp/lib \
  verify_finite.cpp -lgmpxx -lgmp -o .build/verify_finite
.build/verify_finite 0 13000
.build/verify_finite 13001 16000
```
