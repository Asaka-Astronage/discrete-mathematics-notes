# 対象と先行の確認


## 原文との照合

§3 末の Conjecture 4 の原文は次の通り。

> The sequence of coefficients of $\mathrm{den}(n,x)$ is log-concave except for $n=3,5,6,7$.

$n$ は正整数。$D_n=\deg_x\mathrm{den}(n,x)$、$c_j=[x^j]\mathrm{den}(n,x)$ とすると、例外の外のすべての $n$ について、すべての $1\le j<D_n$ で $c_j^2\ge c_{j-1}c_{j+1}$ という命題である。等号を許す。各例外では少なくとも一つ厳密に逆向きの不等式がある。対象の定義・範囲・量化は依頼文と一致した。[§3 の予想4](https://arxiv.org/html/2605.10512v2#:~:text=Conjecture%204.)

分母は通常分割の $\mathrm{den}^*(n,x)/G(n,x)$。Prop. 3.8(a) の指数は $a_{n,i}=1+\lfloor\log_2(n/i)\rfloor$、積は $1\le i\le n$。整数実装では正整数 `n//i` のビット長に等しい。補足すると、回文性の箇所は Prop. 3.9(a)、単峰性は同 (b) である。Prop. 3.10 は隣接する $n$ の分母の商を与える。[Prop. 3.8–3.10](https://arxiv.org/html/2605.10512v2#:~:text=Proposition%203.8.)

著者は予想3・4を実験に基づくと記している。§3 末には予想4を調べた最大の $n$ や計算表はない。今回は原文が具体的に挙げた4例外をすべて再現し、下記の公開定理の有限範囲 $1\le n\le32$ も独立に照合した。著者の未記載の計算範囲については比較できない。[§3 末](https://arxiv.org/html/2605.10512v2#:~:text=experimental%20evidence)

## 先行の調査

- 引用論文 Evan Chen, Ken Ono, Jujian Zhang, *Reciprocals of Partition Polynomials* の最新版は v2。§1.2.1 は同じ予想4を掲げ、§1.3 Table 1 で Open とする。同論文の二進分割の分子に対する $n=4$ の反例は別の対象である。[版履歴](https://arxiv.org/abs/2605.21718) ／ [Table 1](https://arxiv.org/html/2605.21718v2#S1.T1)
- GitHub の README 全文を含むリポジトリ検索で `"subsum polynomials" in:name,description,readme` および `"BBFM" "denominator" in:readme` を照合し、Anish Lakkapragada のプロジェクトに到達した。公開ソースの `conjecture4_through_32` は $1\le n\le32$ の分類、`conjecture4_large_n_strict` は $n\ge 2^{10^8}$ の全内部次数での厳密不等式を述べる。さらに `source_four_either_edge` は $4\min(j,D_n-j)\le\lfloor\log_2 n\rfloor+1$ を扱う。公開ファイルで定理の仮定・結論を照合した。先行プロジェクト全体の Lean ビルドは行っていない。公開エントリでは全域の予想4を明示的に open としている。[固定コミットの定理](https://github.com/anish-lakkapragada/bbfm-conjectures/blob/78578a9d633703c71631c8865f0f1a8b365905a8/BBFM/Results.lean) ／ [端の定理](https://github.com/anish-lakkapragada/bbfm-conjectures/blob/78578a9d633703c71631c8865f0f1a8b365905a8/BBFM/Denominator/SourceFourEdges.lean)
- リポジトリ検索でもう一つ該当した Stanley–Zanello のプロジェクトは階段形内の分割を扱い、本論文を引用している。[対象と結果](https://github.com/arowana92/stanley-zanello-central-unimodality)
- 指定された solved-conjectures の `CONTENTS.md` を開き、`2605.10512`、`subsum polynomial`、Ballantine、Feigon、Maurischat は一致なし。Beck では Matthias Beck の別問題が該当した。同リポジトリ内の issues を GitHub 検索で `"subsum polynomial" in:title,body,comments` としても該当なし。GitHub 全体の同じ issue 検索は別件を返し、arXiv 番号での検索は空だった。[指定一覧](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md) ／ [リポジトリの issue 検索](https://github.com/1337isnot1337/solved-conjectures/issues?q=is%3Aissue+%22subsum+polynomial%22)
- Web でも論文名・arXiv 番号・4著者名と `denominator`、`log-concavity`、`Conjecture 4`、`BBFM`、`proof` を組み合わせ、同じ著者の続報を含めて検索した。取得できた資料では全域の解決を確認できなかった。Google Scholar の引用リンクは Cache miss、OpenAlex と Semantic Scholar の API からも今回の取得経路では全件リストが得られなかった。既知の引用論文・著者検索・GitHub で補った。先行の網羅性は保証できない。

## 実験の起点

指定 Python の標準ライブラリで積を直接展開した。4例外で違反する全添字は次の通り。

| $n$ | $D_n$ | 違反する $j$ | 最小の $j$ の係数3個 | その差 $c_j^2-c_{j-1}c_{j+1}$ |
|---:|---:|---|---|---:|
| 3 | 7 | 2, 5 | 2, 2, 3 | −2 |
| 5 | 19 | 5, 14 | 11, 14, 18 | −2 |
| 6 | 28 | 2, 5, 8, 20, 23, 26 | 3, 5, 9 | −2 |
| 7 | 35 | 2, 5, 30, 33 | 3, 5, 9 | −2 |

$n=1$ は内部添字が空である。$n=2$ の係数は $(1,2,2,2,1)$ で、$j=2$ では等号が成立する。原文の弱い不等号を用いた。

再現には作業ディレクトリで次を実行する。全数探索と証明の検算手順は RESULT.md に記載した。

```sh
python3 -B search.py reproduce
```
