
Nevena Marić の予想5.1には、全対象を覆う Mapika の Lean 証明がある。2026年11月28日に証明がマージされ、公開 CI ではコンパイルと公理の監査が成功している。今回、予想との対応をマージ時点のソースで照合し、指定の停止条件に従って反例探索を終了した。[証明 PR #19334](https://github.com/lefttosolve2/open-math-agents/pull/19334)・[CI の検査結果](https://github.com/lefttosolve2/open-math-agents/actions/runs/46104882045/job/140855279370)

## 対象

任意の整数 \(n\ge7\) について \(N=\binom n2,\ h=\lfloor n/2\rfloor\) とする。完全グラフの辺 \((i,j)\), \(1\le i<j\le n\), を辞書順に1から数え、第 \(t\) 辺の重みを \(r^{N-t}\) とする。\(W(S;r)\) はちょうど一端が \(S\) に入る辺の重みの和、\(C_j=\{1,\ldots,j\}\)。\(1\le j<h\) に対し \(r_j(n)\) は \(W(C_j;r)=W(C_{j+1};r)\) の \((1,2)\) 内の唯一の根である。\(r_0(n)=2\) とし、図5の説明に従って最終区間の左端を1と読む。予想は、すべての \(1\le k\le h\) と実数 \(r_k(n)<r<r_{k-1}(n)\) に対し、すべての \(S\subseteq[n]\) で \(W(S;r)\le W(C_k;r)\) が成り立つ、というもの。閾値そのものは対象外である。[原論文の版履歴](https://arxiv.org/abs/2603.08876)・[v1 本文 §2、定理4.7・4.10、予想5.1、図5](https://arxiv.org/html/2603.08876v1)

## 先行証明が指定の \(C_k\) を与える理由

1. 公開 Lean 定理は各 \(n\ge7\) と各実数 \(1<r<2\) に対して、ある **一つの** \(1\le j\le h\) が存在し、すべての \(S\) で \(W(S;r)\le W(C_j;r)\) と述べる。頂点を0から数えているが、辺の指数は辞書順でその後に来る辺の本数なので、原論文の \(N-t\) と一致する。[形式化した命題と定義](https://github.com/lefttosolve2/open-math-agents/blob/a080cc0d9bcdb88e9f62c36b7bb609f3507634d2/statements/arxiv-2603.08876.lean)・[その型を証明する OMA.solution](https://github.com/lefttosolve2/open-math-agents/blob/a080cc0d9bcdb88e9f62c36b7bb609f3507634d2/proofs/arxiv-2603.08876.lean#L4562-L4565)
2. 予想の開区間とその添字 \(k\) を固定する。Marić の定理4.10をこの \(j\) に適用すると \(W(C_j;r)\le W(C_k;r)\) である。[原論文の定理4.10](https://arxiv.org/html/2603.08876v1#S4.SS3)
3. よって任意の \(S\) に対し \(W(S;r)\le W(C_j;r)\le W(C_k;r)\)。これが予想5.1の要求する不等式である。

## 確認範囲

原論文の数値検証は \(n\le21\) の全カットを対象とした格子探索と、\(7\le n\le100\) の各閾値区間20点における \(\{1,\ldots,j,n\}\) との比較だった。先行定理は実数区間全体・すべての \(n\ge7\)・全カットを対象とする。今回は先行確認で停止したため、著者の数値実験の追試、独自探索、ローカルでの Lean 再コンパイルは行っていない。[原論文 Appendix B](https://arxiv.org/html/2603.08876v1#A2)

原論文の版履歴、著者の業績一覧とコード、指定の解決済み目録、GitHub の issue・PR、Web の論文番号・題名検索を確認した。決め手は論文番号で見つかった証明 PR とその検査記録だった。引用索引の被引用件数と、この証明の査読出版状況は未確認。検索語と再照合手順は [SETUP.md](SETUP.md) に記載した。
