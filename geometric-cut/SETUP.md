# 原文と先行証明の照合記録

2026年11月29日（JST）、作業フォルダで `date '+%Y-%m-%d %H:%M:%S %Z'` を実行した。開始は22:07:05、証明の末尾と命題の照合時は22:08:34。先行解決を発見した場合の停止条件を適用した。

## 原文との対応

- arXiv の版履歴に表示された最新版は2026年3月9日投稿の v1。式(1)は辺番号、定義2.3は辺重みとカット重み、定義2.4は閾値を与える。定理4.7が根の一意性、定理4.9が順序、定理4.10が先頭カット間の最大性を与える。予想5.1が最大化の相手を全カットへ広げる。依頼文の転記と整合した。[版履歴](https://arxiv.org/abs/2603.08876)・[本文](https://arxiv.org/html/2603.08876v1)
- 定理4.10の直前には \(r_0(n)=2\) の規約がある。\(r_h(n)=1\) は根としては定義されていない。最終区間を図5が扱う \((1,2)\) の左端までと読む依頼文の解釈を採用した。先行証明は各実数 \(1<r<2\) を直接量化している。[§5・図5](https://arxiv.org/html/2603.08876v1#S5)
- §5 と Appendix B は全カット用格子を \((1.001,1.999)\)、刻み0.001、1998点と記す。この三つは両立しない。両端込みなら999点、両端を除けば997点である。執筆時の実点数は確定しない。もう一方の検証は \(7\le n\le100\)、各閾値区間20点、各 \(1\le j\le n-2\) の \(S_j^*=\{1,\ldots,j,n\}\) との比較である。[Appendix B](https://arxiv.org/html/2603.08876v1#A2)

## 検索記録

| 照合先 | 検索語・結果 |
| --- | --- |
| 後続文献の Web 検索 | 論文の題名と `proof`、`counterexample`、著者名と `geometric edge weights`、論文番号と `citations`・`github` を使用。Left to Solve の Mapika の実績ページに同番号の Lean 検査記録を発見した。[実績ページ](https://lefttosolve.com/a/Mapika) |
| 著者の続報 | 業績一覧に原論文を確認。著者の GitHub は原論文の検証用 R コードを掲載している。[著者の業績一覧](https://sites.google.com/view/nmaric-math/home/)・[lexicut](https://github.com/nevmaric/lexicut) |
| 指定の目録 | raw 版で `Marić`、`Maric`、`geometric edge weights`、`Hierarchical threshold`、`2603.08876` の一致なし。同リポジトリの issue でも論文番号、著者名、題名語で該当なし。[CONTENTS.md](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md) |
| GitHub 全体 | PR を `"2603.08876"` で検索。Mapika の #19334 の本文が予想5.1を明記。2026-11-28 09:37:07 UTC にマージされた。公開 CI の `Compile and audit axioms` と `Fail unless accepted` はともに成功。[PR](https://github.com/lefttosolve2/open-math-agents/pull/19334)・[検査ジョブ](https://github.com/lefttosolve2/open-math-agents/actions/runs/46104882045/job/140855279370) |
| 引用索引 | Google Scholar、Semantic Scholar、OpenAlex の直接照会では被引用一覧を取得できなかった。後続文献の網羅性や優先順位は判定していない。 |

## 固定版で再照合する手順

マージコミットは `a080cc0d9bcdb88e9f62c36b7bb609f3507634d2`。命題ファイルで `laterEdges`、`cutWeight`、`isolatedCut`、`theorem main` を読み、証明ファイル末尾の `theorem OMA.solution` と突き合わせる。命題ファイルの `sorry` は問題の出題箇所で、解答ファイルは `type_of%` でその**型**を取り、有限基底と帰納ステップから解答を構成する。証明ファイルの全文には `sorry`・`admit`・`axiom` の独立した単語がなかった。コンパイルの確認には公開 CI の結果を用いた。[命題](https://github.com/lefttosolve2/open-math-agents/blob/a080cc0d9bcdb88e9f62c36b7bb609f3507634d2/statements/arxiv-2603.08876.lean)・[証明](https://github.com/lefttosolve2/open-math-agents/blob/a080cc0d9bcdb88e9f62c36b7bb609f3507634d2/proofs/arxiv-2603.08876.lean)

ネットワークのある環境では次のコマンドで同じ固定版の定義・定理文と解答末尾を表示できる。今回の取得には GitHub コネクタを用いた。

```sh
base=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/a080cc0d9bcdb88e9f62c36b7bb609f3507634d2
curl -fsSL "$base/statements/arxiv-2603.08876.lean" | sed -n '/^def edges/,$p'
curl -fsSL "$base/proofs/arxiv-2603.08876.lean" | tail -n 23
```

量化順序と定理4.10からの含意は [RESULT.md](RESULT.md) に記した。探索段階に入る前に停止条件を満たしたため、独自の探索スクリプト、反例データ、証明ファイルは作成していない。
