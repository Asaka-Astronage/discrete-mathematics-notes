# 原文、先行記録、再現条件

## 版と対象

2026年11月29日に arXiv の版履歴と両版の本文を確認した。v1 は3月9日、最新版 v2 は10月21日（ともに UTC）。v1 にはこの番号付きの問いがなく、古い要旨を表示する検索結果がある。v2 §5 の Proposition 5.1 は素数の場合、Theorem 3.6 と Corollary 3.7 は上端に関する結果を与える。Question 1 の前の段落に依頼文どおりの12例が並ぶ。[版履歴](https://arxiv.org/abs/2603.08867) ／ [v1](https://arxiv.org/html/2603.08867v1) ／ [v2 §5](https://arxiv.org/html/2603.08867v2#S5)

依頼文と原文で、頂点集合、隣接、支配、対数凹性の添字、問いの量化に差はない。素因数台による一般の分解の正確な位置は §3、式 (3.10) と Theorem 3.1 の式 (3.11)。§2 には単元・非単元の分解と具体例がある。後半の原文は “Can unimodality be established uniformly from the prime-support decomposition without further hypotheses on the prime factors?” であり、方法まで指定している。[v2 §3](https://arxiv.org/html/2603.08867v2#S3) ／ [Question 1](https://arxiv.org/html/2603.08867v2#S5)

## 先行の照合

- **直接の先行証明。** GitHub コード検索で論文番号と “log-concavity” を併用して、Dawson Metzger-Fleetwood, *Strict log-concavity of the full co-maximal graph domination polynomial* を発見した。2026-11-27 22:29:42 UTC のコミットに紹介ページ、2ページの証明 PDF、有限検査器、グラフ列挙器が収録されている。PDF の定理の頂点集合、隣接条件、支配集合数、$n,k$ の範囲を原問と照合し、本文の二項係数評価と場合分けを確認した。PDF の SHA-256 は df0158d719e5f930c3e1959ab1cedaa1fec54b9e815ec525a3ccd3f58d04126f。公開検査器の出力は 946。手元の独立実装は $A_j=\binom nj-\binom{N-1}j$ という同値な式を使い、同じ946件を通過した。[公開時のコミット](https://github.com/dawsonamf/personal-website/commit/738187310aa90d3f9de5452071c23b062f804832) ／ [証明 PDF](https://github.com/dawsonamf/personal-website/blob/738187310aa90d3f9de5452071c23b062f804832/public/math/co-maximal-graph-domination-polynomial/v1.pdf) ／ [公開検査器](https://github.com/dawsonamf/personal-website/blob/738187310aa90d3f9de5452071c23b062f804832/public/math/co-maximal-graph-domination-polynomial/v1/rather_binomial_check.py)
- **元論文を引用する後続。** Elham Mehdi-Nezhad の11月5日提出稿は参考文献 [20] で対象論文を引用し、§5.2 でグラフ多項式を扱う。そちらの Problem 7.3 の $\mathcal G(\mathbb Z_n)$ は非単元から Jacobson 根基を除いたグラフで、今回の頂点集合とは異なる。[後続論文 §5.2 と Problem 7.3](https://arxiv.org/html/2611.08022v1)
- **同じ著者の続報・関連論文。** Rather の4月稿では独立支配集合、5月稿では非単元部分の頂点連結度を扱う。著者の業績ページも確認した。[arXiv:2604.03966](https://arxiv.org/abs/2604.03966) ／ [arXiv:2605.01565](https://arxiv.org/abs/2605.01565) ／ [著者の業績](https://sites.google.com/view/bilalahmadrr/publications)
- **指定の一覧と GitHub。** CONTENTS.md を著者名 Rather、co-maximal、domination polynomial で照合。Rather 名義の項目に book graph の支配根の問題があり、今回の全係数分類との一致は確認できなかった。GitHub の Issue 検索で同リポジトリ内の “co-maximal” は0件。リポジトリを限定せず論文番号と “domination” で検索すると、元論文に言及する頂点カットの Issue が見つかった。上記の証明は Issue でなくコード検索に現れた。[指定一覧](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md) ／ [別問題の Issue](https://github.com/the-omega-institute/trureturing/issues/25691)
- **Web・被引用検索。** 元論文の表題そのもの、および “co-maximal”, “domination polynomial”, “log-concavity”, “unimodality”, “Rather”, “proof”, “2603.08867” の組み合わせを調べた。一般グラフに関する既知結果として、threshold graph の対数凹性と、大きな universal vertex 付きグラフの単峰性も照合した。Google Scholar、Semantic Scholar、OpenAlex の被引用全件は取得できず、論文本文の引用と GitHub 収録資料で補った。[Omar](https://arxiv.org/abs/2601.14494) ／ [Zhang](https://arxiv.org/abs/2111.00641)

## 係数の数え方

**素因数台による実装。** $n=\prod_{i=1}^r p_i^{a_i}$ とし、ある剰余類を割り切る素数の添字集合をその台 $S$ とする。$c=n/\operatorname{rad}(n)$ とおくと、台の重みは $w_S=c\prod_{i\notin S}(p_i-1)$。単元を含む集合は $(1+x)^n-(1+x)^{n-\varphi(n)}$ で数える。残りは占有する非空の台の族を全数列挙する。未占有の台と交わらない占有台がなければ、その族は棄却する。占有台 $S$ に交わらない別の占有台があれば $(1+x)^{w_S}-1$、なければ $x^{w_S}$ を掛ける。全台 $[r]$ は常に全頂点が強制されるため最初から含める。係数の取り出しには整数 $x=2^{n+1}$ を代入する。各係数は $2^n$ 以下なので、基数の桁の間に繰り上がりは生じない。[Theorem 3.1](https://arxiv.org/html/2603.08867v2#S3)

**頂点からの独立実装。** 各頂点 $a$ に対し、$a$ 自身と $\gcd(a,b,n)=1$ の $b$ を集めた閉近傍を構築する。頂点を選ぶ枝と選ばない枝に分け、未被覆の頂点集合を保持する。全頂点が被覆された枝では残りの選択を二項係数で足し、残りの全閉近傍を合わせても被覆できない枝では 0 を返す。同一の状態はメモ化する。この計算は素因数分解を使わない。

二つの実装の全係数一致に加え、Example 2.9 の $n=15$ の係数列、Example 2.6 の $n=32$ の式、Example 2.11 の $n=30$ の部分グラフ多項式を照合した。最後の例では原文の部分グラフの係数に、単元を含む集合の寄与と、0 を選ぶことによる1次のずれを正しく加えて全グラフと比較した。[原論文 §2](https://arxiv.org/html/2603.08867v2#S2)

## 再現コマンド

作業フォルダで次を実行する。すべて標準ライブラリのみ、単一プロセスで実行できる。

    py=python3
    "$py" -B search.py --authors
    "$py" -B search.py --through 250 --graph-through 40
    "$py" -B search.py --values 256 343 625 1024 486 675 900 231 385 420 510
    "$py" -B search.py --prior

最初のコマンドは著者の12例の全係数を出力する。次の2コマンドはそれぞれ249件・31,125添字、11件・5,844添字を照合し、違反のあった整数はどちらも0件。最後のコマンドは先行証明の有限部分を再現する。

## 実施時刻
