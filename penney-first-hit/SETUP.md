# 対象、先行確認、再現手順

## 対象と原文照合

2026年11月29日 11:44 JST に作業を開始した。arXiv の投稿履歴は 2026年11月11日の v1 のみ。Himaghna Roy Choudhury, *The rotation strategy wins Penney’s game for permutations*, §7, Question 7.1 は次の問いである。[版履歴](https://arxiv.org/abs/2611.28063)・[§7](https://arxiv.org/html/2611.28063v1#S7)

> Is $b_n>a_n$ for every $k\geq 3$, every $A\in\mathfrak{S}_k$ and every $n>k$?

- 任意の $k\ge3$ と $A=a_1\ldots a_k\in S_k$ に対し $B=a_k a_1\ldots a_{k-1}$ を固定し、任意の $n>k$ を問う。連続窓の標準化は、その窓内での各値の順位を元の順で並べる操作である。
- $a_n,b_n$ は、長さ $n$ の順列を左から読んだとき、両パターンのいずれかに初めて当たる窓が最後の窓であり、その型がそれぞれ $A,B$ である順列数。$n=k$ ではともに1。
- 依頼文との定義・範囲・不等号の差はなかった。Lemma 4.2 の明示的な主張はクラスタ係数 $d_{k+1}\ge1$ で、§7 がその計算から $b_{k+1}-a_{k+1}\in\{1,2,3\}$ を取り出している。一般の $n$ でクラスタ係数と初出差を同一視することはできない。[§4](https://arxiv.org/html/2611.28063v1#S4)
- 付録A表5は $3\le k<n\le11$ の36組について $\min_A(b_n-a_n)$ を掲載する。原著の定理1.3は全時刻を足した勝率についての定理である。[付録A](https://arxiv.org/html/2611.28063v1#A1)

## 先行結果の確認（11月29日 JST）

| 確認先 | 検索と確認内容 |
|---|---|
| arXiv と Web | arXiv ID、論文題名、著者名と “Penney”, “rotation”, “first hit”, “pointwise”, “finite-horizon”, “Question 7.1” を組み合わせ、当日までの続報・引用を検索。原著と著者の公開資料に全称命題の解答は見当たらなかった。[原著](https://arxiv.org/abs/2611.28063)・[著者の計算・Leanの対象一覧](https://github.com/bvrtoverfitprimes/penney-rotation) |
| 元の回転予想 | Elizalde と Lin の v4 は全勝率についての予想と、小さい長さに対する初出数の漸化式を扱う。[原著](https://arxiv.org/html/2404.06585v4) |
| solved-conjectures | 指定の CONTENTS.md で “Choudhury”, “Penney”, “rotation strategy”, “2611.28063” の一致なし。同リポジトリの Issue 検索 “Penney” も該当なし。[カタログ](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md) |
| GitHub 横断 | “permutations”, “first-hit”, “Penney” の Issue 検索で、**同一問題の先行探索**が見つかった。2026年11月26日の実行記録は $k=3,\ 12\le n\le70$ と $k=4,\ 12\le n\le24$ の全666セルで厳密に正と報告している。終端判定の “refuted” の対象はその有限範囲に反例が存在するという登録事象である。結果コメントに任意時刻は未解決と明記されている。[Issueと実行結果](https://github.com/the-omega-institute/trureturing/issues/34552#issuecomment-7199012969) |
| 同プロジェクトの続報・PR | 同リポジトリで “Penney” を再検索。別の Issue は Question 7.2 の漸近的な勝率差を扱う。論文ID、著者・問いを組み合わせた横断検索でも今回の全称命題を解くPRを特定できなかった。[Question 7.2 の記録](https://github.com/the-omega-institute/trureturing/issues/34951) |
| 引用索引 | arXiv に掲載された Google Scholar、SciX、Semantic Scholar の各リンクを開いたが、取得キャッシュから被引用一覧を回収できなかった。OpenAlex の DOI 照会でも一覧は得られず、被引用数は不明。AFTD のニュースファイルは GitHub 経由で読み、論文IDの項目が Lemma 3.1 のクラスタ重みの形式化であることを確認した。[AFTD の記録](https://github.com/rainwangphy/aftd-platform/blob/main/web/news.json) [arXiv の引用リンク](https://arxiv.org/abs/2611.28063) |

上記は公開検索の到達範囲である。先行する有限探索を区別し、文献・投稿すべてについての優先性は主張しない。

## 計算の再現

以下をこの作業フォルダで順番に実行する。Python は指定の処理系と標準ライブラリ、C++ は Clang の C++17 と符号付き128ビット整数を使う。各プログラムは単一スレッド。コンパイラの一時ファイルは作業フォルダに置く。

~~~sh
export TMPDIR="$PWD"
py=python3

clang++ -std=c++17 -O3 -fno-modules reproduce.cpp -o reproduce
./reproduce > table5.csv

clang++ -std=c++17 -O3 -fno-modules suffix_search.cpp -o suffix_search
./suffix_search 3 33 > search3.csv
./suffix_search 4 33 > search4.csv
./suffix_search 5 24 > search5.csv
./suffix_search 6 15 > search6.csv
./suffix_search 7 13 > search7.csv

"$py" -B certify_small.py > small_certificates.csv
clang++ -std=c++17 -O3 -fno-modules boundary_enum.cpp -o boundary_enum
./boundary_enum > boundary_direct.csv
"$py" -B check_overlaps.py
"$py" -B audit.py

sh check_lean.sh
~~~

- **表5**　`reproduce.cpp` は11種類の値からの重複のない列を深さ優先で調べる。長さ $n$ の同じ順列型は $\binom{11}{n}$ 回ずつ現れるので割り戻す。各窓の型 $P$ について過去に $P$ がなく、相手型もなければ、その時刻の初出数に加算する。$P=A$ の負寄与と $P=B$ の正寄与は別々に計上する。表の36値と突き合わせて終了する。
- **範囲外の探索**　`suffix_search.cpp` は、既読末尾のうち $A$ または $B$ の接頭パターンである最長のものを保持する。次の値を付けてできる有効な接頭パターンは、直前にその1文字短い接頭パターンを持つ。従って、必要な既読値はこの最長末尾の中にすべて残る。既読値を小さい順に並べ、それぞれより小さい未読値の個数を保持する。残り $h$ 個のうち次に使う第 $r+1$ 小の値を $r=0,\ldots,h-1$ の全てで試す。それ以前の初出は0、最終段の初出は $B$ なら $+1$、$A$ なら $-1$。初期状態を空にした値が長さ $h$ での正確な差となる。各状態の和の絶対値は $h!$ 以下で、実行上限 $h=33$ は符号付き128ビットに収まる。相補対は一方のみ計算し、全 $A$ を網羅する。
- **8項の証明書**　`certify_small.py` は最長末尾への圧縮を使わず、既読の最後の $k-1$ 項をすべて持つ。証明第5節の漸化式を直接実装する。`boundary_enum.cpp` はさらに独立に、$k=3,4$ で $10!,11!$ 個の完成順列を直接列挙して同じ検査をする。後者では大小反転の代表化も使わない。
- **重なり**　`check_overlaps.py` はギャップごとの二項係数の積と `Fraction` を使い、$k=5,6,7$ の全 $A$ について証明の式 (1) の右辺を検算する。`audit.py` は残されたCSV同士を照合し、範囲・正値・独立計算の一致を検査する。さらに $k=5,6,7$ で、証明の式 (1) を直接計算した生存確率および初出差と照合する（計18,900組）。
- **Lean**　`check_lean.sh` は `frankl_lab/lean-toolchain` に対応する既設 Lean を起動し、同プロジェクトの mathlib 等を `LEAN_PATH` で読み込む。実行は1スレッド、メモリ指定は3500 MB。Leanファイルの検査範囲は [RESULT.md](RESULT.md) に記す。
