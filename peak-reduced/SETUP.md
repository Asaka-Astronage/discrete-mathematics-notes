# 原文と先行の照合


## 対象

Per Alexandersson と Leonardo Saud Maia Leite の *Peaks and peak-nestings on unit interval graphs*。提出履歴にあるのは 2026-09-29 17:38:35 UTC の v1 のみ。§6.1 の Conjecture 6.8 は収穫記録の文面と一致する。[arXiv 版履歴](https://arxiv.org/abs/2609.38084) ／ [§6.1](https://arxiv.org/html/2609.38084v1#S6.SS1)

> The coefficients of $\mathrm{Pnest}_{\mathcal R(n)}(t)$ and $\mathrm{Pnest}^{c}_{\mathcal R(n)}(t)$ form log-concave sequences for every $n\ge0$.

§2.1 の対数凹性は、各多項式の係数を次数順に $a_0,\ldots,a_d$ としたとき、全ての $1\le j<d$ で $a_j^2\ge a_{j-1}a_{j+1}$ が成り立つこと。§6.1 の $n=0$ の両多項式は順に $1,0$。$n\ge1$ では Lemma 6.6 により長さ $L=n-1$ の非負の橋を数える。始点・終点の高さは 0、歩増分は $-1,0,1$。高さ $h$ は途中も含めた最大値で、次数は $j=h+1$。通常版は全ての Motzkin 路、連結版は高さ 0 の水平歩を禁じた Riordan 路。$n=1$ では両方とも空路を数えて $t$、$n=2$ では連結版は零多項式となる。[定義と補題・式 (6.2)–(6.3)](https://arxiv.org/html/2609.38084v1#S6.SS1)

著者は $0\le n\le200$ で両方の対数凹性を Mathematica で検証している。同じ段落の $89,95$ は $a_j/\binom dj$ に対する超対数凹性が破れる最小の $n$ を指す。原文と依頼文との間に対象を変更する差は見当たらない。[Table 12 と Conjecture 6.8](https://arxiv.org/html/2609.38084v1#S6.SS1)

## 先行調査の記録

- 指定の目録を開き、`Alexandersson`、`Leite`、`peak-nesting`、`reduced unit interval` を照合した。Alexandersson の別問題を確認したが、6.8 の解決を示す項目は見当たらなかった。[solved-conjectures/CONTENTS.md](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md)
- GitHub の issue の題名・本文・コメントを論文番号で検索。Davis のリポジトリでは `"peak-nesting"`、Omega のリポジトリでは `"reduced unit interval graphs" "6.8"` でも検索した。#183 の本文・コメントと #25927 の本文が扱うのは、一般版とその連結版の超対数凹性を主張する 3.14。#156 の関連コメントは #183 を参照していた。#183 にある $n=210,222$ は 6.8 の反例には該当しない。[Davis #183](https://github.com/1337isnot1337/solved-conjectures/issues/183) ／ [Omega #25927](https://github.com/the-omega-institute/trureturing/issues/25927) ／ [Davis #156](https://github.com/1337isnot1337/solved-conjectures/issues/156)
- 書名の完全一致、`2609.38084`、`peak-nesting`、`6.8`、著者名、`Motzkin Riordan height log-concavity proof counterexample` を組み合わせて Web を検索し、両著者の arXiv 著者検索・Alexandersson の論文リストも調べた。後の共著論文 2610.41502 が扱うのは sink 多項式。6.8 を解決した続報はこの検索では見つからなかった。[著者の論文リスト](https://alexandersson.symmetricfunctions.com/papers.html) ／ [後の共著論文](https://arxiv.org/abs/2610.41502)
- 原論文から Google Scholar・Semantic Scholar・SciX の被引用リンクを開いたが取得できず、OpenAlex でも被引用一覧を取得できなかった。全引用文献を調べたとはいえない。論文を参照する OEIS A097862 は Motzkin の高さ別計数と列の母関数を掲載する。2020 年の MathOverflow の問いは水平歩のない Dyck 路の高さ分布で、表示された回答は実根性についてのもの。[arXiv の References & Citations](https://arxiv.org/abs/2609.38084) ／ [OEIS A097862](https://oeis.org/A097862) ／ [MathOverflow](https://mathoverflow.net/questions/355783/logconcavity-of-height-of-dyck-paths)

- GitHub の既定ブランチのファイル検索でも論文番号と `"peak-nesting" "6.8"` を確認した。Davis 側の論文番号のヒットは別の Fuss–Catalan 問題の先行調査記録。Omega 側のこの語の組合せでは該当ファイルを検出できなかった。[Davis の該当ファイル](https://github.com/1337isnot1337/solved-conjectures/blob/f58b5be56e1e9dae20f08c559ff863d82795f5ed/results/alexandersson-fuss-catalan/NOVELTY.md)

## 著者範囲の再現と付随する数値の差

`reproduce.py` は二通りに各係数を求める。方法 1 は上限高さ $h$ ごとの三重対角行列で長さを一歩ずつ進める。方法 2 は式 (6.2)–(6.3) の初回帰分解を累積個数に適用する。高さ上限 $h$ の個数を $B^X_h(L)$ と書くと、$L\ge1$ では

$$
B_h^X(L)=\mathbf1_{X=M}B_h^M(L-1)
   +\sum_{i=0}^{L-2}B_{h-1}^M(i)B_h^X(L-2-i).
$$

$h\ge0$ で $B_h^X(0)=1$、上限 $-1$ の個数は全長で 0。差 $B_h^X-B_{h-1}^X$ が高さちょうど $h$ の個数となる。両実装の全係数が $0\le n\le200$ で一致し、Table 12 の $0\le n\le10$ も全項一致した。通常の対数凹性は各版 9,900 箇所全てで成立した。[式 (6.2)–(6.3) と Table 12](https://arxiv.org/html/2609.38084v1#S6.SS1)

**超対数凹性の初失敗の位置には差がある。** 多項式の実次数を $d$ とし、定数項からの次数 $j$ を用いる。§2.1 に従うと

$$
U=j(d-j)a_j^2-(j+1)(d-j+1)a_{j-1}a_{j+1}
$$

の非負性と超対数凹不等式は同値。全ての $n$ を順に比較すると、通常版は $(n,d,j)=(80,40,13)$、連結版は $(86,43,14)$ ですでに $U<0$。同一行で違反次数が複数ある場合、ここでは最小のものを示した。論文は順に $89,95$ と記している。この 2 個の証人では $a_j^2-a_{j-1}a_{j+1}>0$ であり、6.8 の著者範囲の再現には支障がない。両辺を有理数 $a_i/\binom di$ で直接比較しても同じ向きになる。具体的な三係数・符号付き整数差は [reproduction.json](reproduction.json) に収録した。この 2 行の三項は Lean でも帯行列から再計数し、二項係数を直接掛けた超対数凹不等式の違反と通常の対数凹不等式の成立を検査した。著者の Mathematica コードの動作・差の原因は未確認。[§2.1](https://arxiv.org/html/2609.38084v1#S2.SS1) ／ [§6.1](https://arxiv.org/html/2609.38084v1#S6.SS1)

## 反射による独立の計数

$L=n-1$。$d=2$ は Motzkin、$d=1$ は Riordan を表す（この節の $d$ は多項式次数とは別）。$p_L(k)=x^{L-k}^L$ は制限のない三歩歩行の変位 $k$ の個数。$p_L(-k)=p_L(k)$ で、$|k|>L$ では 0 である。上限 $h$ に対して $P=2h+2+d$ とおくと、

$$
B_h(L)=\sum_{q\in\mathbb Z}\{p_L(qP)-p_L(qP+d)\}.
$$

実際、各引数に終点高さ $k$ を加えた和を $u_L(k)$ とする。全整数で三項の歩行漸化式を満たし、$P$ 周期かつ $u_L(-d-k)=-u_L(k)$。よって $u_L(h+1)=0$。$d=2$ なら $u_L(-1)=0$、$d=1$ なら $u_L(-1)=-u_L(0)$ であり、後者では底の水平歩が打ち消される。$0\le k\le h$ 上の初期条件 $u_0(k)=\mathbf1_{k=0}$ も一致するので、$u_L(0)=B_h(L)$ が従う。

半直線での総数は $p_L(0)-p_L(d)$（十分大きな $h$ を取る）。この総数から $B_h(L)$ を引いた個数は

$$
T_h=\sum_{q\ge1}\{p_L(qP-d)-2p_L(qP)+p_L(qP+d)\}.
$$

$T_{-1}$ は総数と定義し、$T_{h-1}-T_h$ が係数 $a_{h+1}$。Python 実装は $p_L$ を多項式の対数微分から得る整数漸化式で計算し、全ての比較で二つの積を直接求める。GMP 実装は連続行では三項の歩行漸化式で $p_L$ を更新する。検査の高速化には上位 60 ビットから作る厳密な二進整数区間を用いる。$x$ の下界は $u2^s$、上界は $(u+1)2^s$（上端を含まない）。中央の係数の下界の二乗が両隣の上界の積以上なら不等式が証明でき、決着しなければ元の全桁の整数積を比較する。浮動小数の判定は用いない。

## 探索範囲と読み方

- $0\le n\le600$ は、Python の帯行列と反射公式、C++/GMP の反射公式で全係数が一致。両版を合わせて 179,400 箇所の内部不等式を検査した。[照合結果](runs/crosscheck_600.json)
- それ以降 $n=24000$ まで連続して全高さを検査した。$0\le n\le24000$ 全体では各版 143,988,000 箇所、合計 287,976,000 箇所。出力の `d=2` が Motzkin、`d=1` が Riordan。`zero_neighbor` は隣の係数の少なくとも一方が 0 の検査数で、総件数の内数である。区間別の記録
- 大きい行は $n=32769,100000,100001$ を両版の全次数で検査した。例えば $n=100001$ の行で、両隣が正の次数について $L(a_j^2/(a_{j-1}a_{j+1})-1)$ を最小にする $j$ は通常版で 3254、連結版で 3255。厳密な分数の交差積で順位を決めた。JSON の `floor_1e9_length_relative_gap` はその最小値の $10^9$ 倍の床である。32769 ／ 100000・100001
- $n=1000000,1000001$ の偶奇一対では、各行・各版につき 54 の中央高さ $h$ を選んだ。地上付近、$\sqrt L$ と $L^{3/4}$ 付近、$L/8,L/4,L/3$ と最高高さの近傍を含む。指定値の前後 1 も対象とし、重複・範囲外を除いた。各三係数を全桁で乗算した。試した高さは出力の `center_heights` が全てである。ストリーミング実装は中央三項の全桁が $3\le n\le200$ の全 19,800 検査で帯行列と一致した。[選択・照合コード](sample.py) ／ [帯行列との照合結果](runs/sparse_strip_check.json) ／ 選んだ全高さ

## 証明で使った計算

有限長部分を $L<20000$、すなわち $n\le20000$ と定めた。反射法による全数検査に加え、[verify_finite.cpp](verify_finite.cpp) は各行を隣の行と独立に生成し、全桁の整数積で検査する。具体的には $b_r=z^r^2Q(z)^L$、$b_r=0$ ($r<0$) とすると

$$
 H_L(h)=\sum_{k\ge1}\big[b_{L+d-k(2h+d)}-b_{L+d-k(2h+d)-2k}\big].
$$

この実装は $q_r=[z^r]Q(z)^L$ を $q_{-1}=0,q_0=1$ から $r q_r=(L-r+1)q_{r-1}+(2L-r+2)q_{r-2}$ で行ごとに生成する。この漸化式は $Q(Q^L)'=LQ'Q^L$ の係数比較である。各 $h$ を同じ上限差に依存せず計算し、全高さの和が $p_L(0)-p_L(d)$ に一致することも各行で確認する。7 区間の全走行が終了コード 0 で完了し、各版 99,990,000 箇所、合計 199,980,000 箇所で成立した。各区間の件数は独立に $\sum_n\lfloor(n-1)/2\rfloor$（$n\ge1$）とも照合した。[有限検査の集計とログ名](runs/finite_summary.json)

無限範囲の証明に使う区間検査は [interval_cert.py](interval_cert.py)。全ての区間端点を整数の $2^{-80}$ 倍で保持し、乗除算では外側に丸める。ガウス積分の誤差上界・スペクトル尾部の定数も有理数演算で確認する。Lean では [ProofChecks.lean](ProofChecks.lean) で両壁の反射条件と帯の歩行漸化式の一意性、二行の Cauchy–Binet 不等式、局所的な曲率条件から隣接区間積分の対数凹性を得る補題、微分式の行列式への変換、幾何因子・分散の代数、不等式の有理数予算を形式化した。[SpectralGrid.lean](SpectralGrid.lean) では区間四則演算の包含性と、二分検査が成功すれば入力矩形のすべての点が認証済みの末端矩形に入ることを実数について証明し、独立な三次展開でスペクトルの矩形検査を再実行する。全証明は [PROOF.md](PROOF.md) にあり、有限の全行、三角関数の誤差評価とフーリエ積分評価を含む定理全体の Lean 形式化は行っていない。

証明 §4 の強い中間不等式も、切替点の両側 $L=19999,20000,20001$ で直接照合した。対象範囲の全高さについて各版 19,323 箇所で $2H_L(h)>\rho^2H_L(h-1)+\rho^{-2}H_L(h+1)$ を確認した。$r=L-2h$ とすると $\rho$ は $(2L-r)\rho^2+(L-r)\rho-r=0$ の正根。判別式の平方根を $2^{80}$ 倍して整数平方根で挟み、右辺の上界との比較まで整数だけで行った。[境界での検査結果](runs/tilt_boundary.json)

## 再現コマンド

証明で使う有限計算は、下記の `.build/verify_finite 0 20000`（有限長の全数検査）と `interval_cert.py`（解析評価の有理区間検査）で再現できる。

全ての再現を行うには作業ディレクトリで上から実行する。Python は指定の環境、C++ はインストール済みの GMP を使用した。新規パッケージは不要。下記は逐次実行である。`TMPDIR` とコンパイラ用キャッシュはこのディレクトリの中に置く。

```sh
set -eu
PY=python3
mkdir -p .build
export TMPDIR="$PWD/.build"
export CLANG_MODULE_CACHE_PATH="$PWD/.build"
for target in search sparse verify_finite; do
    clang++ -std=c++20 -O3 -fno-modules -isystem /opt/homebrew/include "$target.cpp" \
        -L/opt/homebrew/lib -lgmpxx -lgmp -o ".build/$target" || exit 1
done

"$PY" -B reproduce.py --max-n 200
"$PY" -B search.py --to-n 600 --crosscheck --native .build/search
.build/search 601 24000 --margin
.build/verify_finite 0 20000
"$PY" -B interval_cert.py
"$PY" -B search.py --from-n 20000 --to-n 20002 --check-tilt
sh check_lean.sh
```

大きい個別行・百万の標本を再現するには以下を実行する。百万の行では、三項係数を外側から 5 個のバッファで流し読みし、必要な周期の像和だけを保存する。$n=100001$ までの全行を連続して走らせるコマンドではない。

```sh
"$PY" -B sample.py .build/sparse --verify-through 200
.build/search 32769 32769 --margin
.build/search 100000 100001 --margin
"$PY" -B sample.py .build/sparse 1000000 1000001
```

区間別の JSON を再現するには、ファイル名 `sweep_A_B.jsonl` に対して `.build/search A B --margin`、`direct_A_B.json` に対して `.build/verify_finite A B` を実行する。$0\le n\le600$ の独立照合には Python の標準ライブラリのみでも `"$PY" -B search.py --to-n 600 --crosscheck` を使える。Lean は指定の frankl_lab の mathlib と同じ 4.37.0-rc1 を使い、同リポジトリの既存ビルドを `LEAN_PATH` から読む。
