# 原文照合と再現手順


## 予想と消去の規約

arXiv の Submission history には 2026-10-07 の v1 のみが載る。HTML と PDF で §3.3.1 の Conjecture 2 と直前の実験段落を確認した。式 (1) のピボットは残る行のうち現在列の絶対値が最大のもの、同率なら最小の行番号である。$B^{(j)}$ は $j-1$ 列消去後の行列。消去した位置にはゼロを置き、下三角に格納する実装上の乗数は段階行列の成分に含めない。[版履歴](https://arxiv.org/abs/2610.10481)・[式 (1)](https://arxiv.org/html/2610.10481v1#S1.E1)・[PDF 12 ページ](https://arxiv.org/pdf/2610.10481v1#page=12)

§3.1 の式 (3) は左上・右上・左下・右下の順に $cA_1,sA_2,-sA_1,cA_2$。§3.3 の記述と Theorem 5 の証明で根と左右の子の独立性も照合した。次数 $N=2^n$ の一般型は $N-1$ 個の独立一様角を使う。依頼文と数学的な食い違いはなかった。512 次での右下成分という観察と、$U$ のどこかという予想を個別に集計した。[§3.1](https://arxiv.org/html/2610.10481v1#S3.SS1)・[§3.3](https://arxiv.org/html/2610.10481v1#S3.SS3)・[§3.3.1](https://arxiv.org/html/2610.10481v1#S3.SS3.SSS1)

## 先行解決の照合

| 照合先 | 検索語・確認内容 | 結果 |
|---|---|---|
| arXiv と Web の前方検索 | `"2610.10481"`、`"Random permutations using GEPP"` に `growth`、`counterexample`、`Conjecture 2` を組み合わせ、元論文を除く arXiv 検索も実施 | この予想を解決した論文を見つけなかった |
| 著者の続報 | 3 著者の姓、`general scalar butterfly matrices`、`GEPP growth factor`、`proof` で検索し、Peca-Medlin の研究一覧と関連論文の対象を確認 | 一般型の本問に該当する解決報告は見つからなかった |
| arXiv が挙げる前身 | 2506.20470 と 2410.20952 の版・題名・要旨 | 前者はピボット確率とノルム、後者は蝶形置換の部分列とサイクルを扱う |
| 関連する成長因子の論文 | 2203.15921、2410.06477 | simple 型での既知結果、または完全ピボット選択での結果は本問と仮定が異なる |
| solved-conjectures の raw 目録 | 全 643 表示行の対象に `Gunawan`、`Peca-Medlin`、`Chenyang Zhong`、`Random permutations using GEPP`、`butterfly`、`2610.10481` を個別照合 | 各語とも一致なし |
| GitHub Issues | 論文番号と正確な題名、目録リポジトリ内の `"butterfly"`、全体の `"butterfly matrices" "growth factor"` | 最初の 3 検索は 0 件。広い検索には LU の並列化に関する Issue などが出たが本問の解決は見つからなかった |
| 引用索引 | arXiv からリンクされた Google Scholar、Semantic Scholar、NASA ADS、および OpenAlex | 完全な被引用一覧は取得できなかった。番号・題名・著者による前方検索で補った |

照合先の一次資料。[著者の研究一覧](https://sites.google.com/view/john-peca-medlin/research)・[前身 2506.20470](https://arxiv.org/abs/2506.20470)・[前身 2410.20952](https://arxiv.org/abs/2410.20952)・[Peca-Medlin–Trogdon](https://arxiv.org/abs/2203.15921)・[完全ピボット選択の論文](https://arxiv.org/abs/2410.06477)・[指定の raw 目録](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md)・[GitHub の題名検索](https://github.com/search?q=%22Random+permutations+using+GEPP%22&type=issues)

## 実行環境と厳密検査

以下はこのフォルダで実行する。今回の環境は arm64、指定の Python 3.15.2、NumPy 2.5.5。NumPy を使うスクリプトは import 前に BLAS のスレッド数を 1 に固定する。各プログラムは 1 プロセスで、同時実行は最大 3 本とした。反例の検査器は両方とも Python 標準ライブラリだけで動く。

```sh
PY=python3
"$PY" -B verify.py counterexample.json
"$PY" -B verify2.py counterexample.json
```

成功時の終了コードはどちらも 0。第 1 の出力には `peak = 63258624/36057875`、`U_max = 145/84`、`min_pivot_gap = 441/24389` が現れる。第 2 は二つの小行列式、同じ成分、同じ最終最大値、差 `12190363/432694500` を返す。保存値の最終ノルムまたは途中成分を書き換えた入力では両検査器が終了コード 1 を返すことも確認した。

```sh
"$PY" -B verify.py --trace counterexample.json > trace.json
```

`trace.json` の `pivots[k-1]` は第 $k$ 列で交換相手になった**その時点の**行番号、`permutation` は最終的な元行番号の並びで、両方とも 1 始まりである。`stages[k]` は $k$ 列消去後の行列全体の最大絶対値。`U` は有理数文字列の 2 次元配列である。

## 最終因子の成分を積で照合する方法

証明書の $U$ は、各成分を 7 個のスカラーの積としても読める。行・列番号から 1 を引いた値の 7 桁の二進表現を、上位ビットからそれぞれ $i_1,\dots,i_7$、$j_1,\dots,j_7$ とする。ビット 0 は左、1 は右と読む。道 $p$ の節点で次の長さ 2 のベクトルを定める。

$$
g_{p,0}=(c,-s),\quad g_{p,1}=(s,c),\qquad
(f_{p,0},f_{p,1})=
\begin{cases}
((1,0),(s/c,1)) & |c|>|s|,\\
((0,1),(1,c/s)) & |s|>|c|.
\end{cases}
$$

式 (3) から、入力の列 $j$ は、その道上の $g$ のテンソル積である。$f_{p,0}$ は最初にピボットを選ぶ側の行を取り出し、$f_{p,1}$ はもう一方の行にその行の倍数を加えて左ブロックを消す。この行操作を子の分解に続けると、元の行を $U$ の行 $i$ に写す線形形式は、その道上の $f$ のテンソル積になる。よって

$$
U_{ij}=\prod_{h=1}^{7}
\left(f_{i_1\cdots i_{h-1},i_h}\cdot g_{j_1\cdots j_{h-1},j_h}\right),
$$

ただし左辺の添字は元の 1 始まりの番号である。右辺を全 $128^2$ 成分で有理数計算し、直接消去の $U$ と成分ごとに一致することも確認した。

## 著者の検証範囲の追試

```sh
"$PY" -B reproduce.py --size 512 --trials 1000 --seed 261010481
"$PY" -B audit_reproduction.py 1 --size 512 --seed 261010481
"$PY" -B reproduce.py --size 512 --trials 20 --seed 261010481 --simple
```

一般型は PCG64 から各標本に 511 個の一様角を幅優先順に割り当てる。行列は式 (3) から、GEPP は倍精度の非ブロック化された 1 列ずつの更新で実装した。各段階で能動なブロックの最大値を取り、初期行列を含めて最大を取る。確定行の成分も、確定までに能動なブロックに一度は現れる。比較は大きいほうの値に対する相対許容差 $10^{-12}$ で行った。原論文の乱数種は確認できなかったため、独立標本での追試である。[追試スクリプト](reproduce.py)・[実行結果](runs/reproduction.json)

| 512 次の標本 | 標本数 | 最大値が最終 $U$ にある | 最大値が右下成分にある |
|---|---:|---:|---:|
| 一般型、全節点で独立 | 1,000 | 1,000 | 180 |
| simple 型の対照、各深さに 1 個の独立角 | 20 | 20 | 20 |

一般型の全標本で、命題 4 の再帰が予測する置換と実際の置換が完全に一致した。全対角成分の絶対値の最大相対誤差は $1.67\times10^{-15}$ 以下。一般型の第 1 標本では $\lVert U\rVert_{\max}=3.102072294218078$、$|U_{512,512}|=2.971793668568618$。この差を受けて、各成分を列の道に沿った積から別に構成し、命題 4 のブロック分解で $U$ 全体を再計算した。逐次 GEPP との最大絶対誤差は $1.78\times10^{-15}$ 以下で、消去段階も直接の Schur 補元で照合できた。この確認を経て同じ式 (3) を使った探索に進んだ。[独立な照合](audit_reproduction.py)・第 1 標本の誤差・[simple 型の対照](runs/simple_control.json)

## 反例探索の再現

角度は $t=\tan(\theta/2)$ で指定する。次の有限格子は、列挙した集合上で全数である。判定自体は倍精度で、全段階最大値と最終最大値の比が $1+10^{-10}$ を超すものを拾う。乱択は独立な節点ごとに指定集合から一様に選んだ。[列挙・乱択スクリプト](search.py)

```sh
"$PY" -B search.py --size 4 --alphabet=0,1/12,-1/12,1/5,-1/5,1/3,-1/3,2/5,-2/5,1/2,-1/2,1,-1
"$PY" -B search.py --size 8 --alphabet=0,1/5,-1/5,2/5,-2/5
"$PY" -B search.py --size 8 --alphabet=0,2/5,-2/5,1/2,-1/2,1,-1
alphabet=0,2/5,-2/5,1/2,-1/2,1,-1,1/6,-1/6
"$PY" -B search.py --size 16 --mode sample --samples 250000 --alphabet="$alphabet"
"$PY" -B search.py --size 32 --mode sample --samples 100000 --alphabet="$alphabet"
for size in 8 16 32; do
  "$PY" -B local_search.py --size "$size" --seed 261010481
done
```

4 次の格子は 2,197 本。8 次の二つの格子は 78,125 本と 823,543 本で、それぞれの集合内の数を示した。乱択は 16 次で 250,000 本、32 次で 100,000 本。いずれも閾値超過は 0 本。局所探索では次の更新で絶対値が $10^{-7}$ より大きく減る成分を選び、その減少前の絶対値を最終最大値で割った値を目的関数にした。8・16・32 次ごとに 307,200 本を評価し、超過候補は 0 本だった。[局所探索の実装](local_search.py)・探索の数値記録

構造を使った探索では、最終因子の左上ブロックの大きさを抑える左分岐と、消去中の右ブロックの成分を増幅する右分岐を組み合わせる。下記のコマンドは左分岐 0～2 回、右分岐 1～4 回の 12 本を走査する。`lefts=1, rights=3` が提出した 128 次の反例である。[構造を使った探索](structured_search.py)・12 本の記録

```sh
"$PY" -B structured_search.py --root 2/5 --turn 2/5 --amplifier=-1/2 --core-a 1/2 --core-d 1/12 --mixer 2/5
```

## 512 次・1,024 次への埋め込みの厳密検算

新しい根の回転を恒等とし、元の木を左の子に置く操作を繰り返す。行列の先頭に反例があるので、元の証明書の行・列番号をそのまま使える。両次数とも独立検査器で同じ途中成分・最終最大値・正の差を得た。

```sh
"$PY" -B - <<'PYCODE'
import json
from pathlib import Path
from verify2 import verify

base = json.loads(Path("counterexample.json").read_text())
for levels in (2, 3):
    d = dict(base, size=base["size"] * 2**levels)
    d["t_by_path"] = {"L"*levels+p: t for p, t in base["t_by_path"].items()}
    answer = verify(d)
    print(d["size"], answer["signed_entry"], answer["U_max"], answer["excess"])
PYCODE
```
