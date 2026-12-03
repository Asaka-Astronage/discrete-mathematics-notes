# 対象と出典


Colin Defant, *Log-Concavity in Narayana Transforms and Stack-Sorting Fibers*, arXiv:2611.13479。版履歴にあるのは 2026-11-10 UTC 提出の v1 のみ。最新版 HTML の §1.1（写像と対数凹性）、§1.2（内部ピーク）、§3.1 式 (12)・命題 3.1（マッチング）、§9.1（母関数恒等式と予想）を確認した。収穫記録との数式上の差はない。[版履歴](https://arxiv.org/abs/2611.13479) ・ [本文](https://arxiv.org/html/2611.13479v1)

対象は任意の整数 $n\ge1$、任意の $\pi\in S_n$ に対する予想 9.3 である。§9.1 の原文は “For every π ∈ Sₙ, the polynomial Γπ(z) is log-concave.” 左端・右端は位置で、右端 b と比較する値は π の b+1 番目にある。下降位置を単独にしたり、右端に使ったりできない。ゼロ多項式も各係数不等式を満たす。§9.1 には 9.3 に固有の網羅検証上限が書かれていない。検算の基準には §1.1 の写像の例、例 3.3 の具体的な係数、§9.1 の恒等式を使う。節 9.1 は予想 9.1 の実根性を仮定すれば 9.3 が従うと述べる。定理 1.1 が実際に証明した多項式は下降数を数える $D_\pi$ である。

## 先行の確認

- 著者自身の研究ページからリンクされた arXiv の著者検索で、新着順の先頭は対象論文だった。題名・番号・著者名に peak、gamma、stack-sorting、proof、counterexample、log-concavity を組み合わせた Web 検索でも、9.3 を全範囲で解決する後続は同定できなかった。[著者ページ](https://sites.google.com/view/colin-defant/research) ・ [arXiv 著者検索](https://arxiv.org/search/math?query=Defant%2C+Colin&searchtype=author&order=-announced_date_first)
- arXiv の被引用リンク（Google Scholar、Semantic Scholar、SciX）および OpenAlex の直接照会では、本環境から有効な被引用全件リストを取得できなかった。引用件数は不明。題名による検索で補った。
- 指定の raw CONTENTS.md を開き、Defant、stack-sorting、Narayana、2611.13479 を照合した。Defant–Engen–Miller の項は Lassalle 数列、Claesson–Dukes–Steingrímsson の項はソートの反復回数に関する別の問題だった。[目録](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md) ・ [#466](https://github.com/1337isnot1337/solved-conjectures/issues/466)
- GitHub の issue 検索で `"stack-sorting" "log-concavity" in:title,body,comments` などを照合した。#31949 の本文が扱うのは重み付き木に対する問い 9.4。論文に付属する Lean リポジトリも確認した。[#31949](https://github.com/the-omega-institute/trureturing/issues/31949) ・ [著者のリポジトリ](https://github.com/AxiomMath/LogNarayana)

- 旧論文 *Fertilitopes* では有効組成の凸包の特徴付けと、下降数多項式の実根性予想の再定式化を確認した。[著者の論文](https://link.springer.com/article/10.1007/s00454-023-00488-y)

## 計算の再現

作業フォルダをカレントディレクトリにし、次のコマンドを順に使う。Python 側の計算は標準ライブラリだけを用いた。全順列の状態をまとめる探索のコマンドと C ライブラリの構築方法は [ENUMERATION.md](ENUMERATION.md) にある。乱数の種と全数検査の上限は各記録にも含めた。

```sh
py=python3
"$py" -B reproduce.py --max-n 11
"$py" -B audit.py
"$py" -B degree_bounds.py
"$py" -B boundary_bounds.py
"$py" -B tail_bounds.py 15
"$py" -B excess.py 10
env TMPDIR="$PWD" CLANG_MODULE_CACHE_PATH="$PWD/.clang-cache" /usr/bin/clang -O3 -fno-modules -dynamiclib symbolic_batch.c -o symbolic_batch.dylib
"$py" -B excess_native.py 1 10
"$py" -B search.py 48 --per-kind 1000 --local-steps 1300
"$py" -B search.py 96 --per-kind 900 --local-steps 1400
"$py" -B search.py 144 --per-kind 400 --local-steps 550
for n in 160 256 384
do
  "$py" -B edge_search.py "$n" --trials 9000
done
"$py" -B laminar_search.py --max-e 36 --trials 2000
"$py" -B laminar_search.py --max-e 80 --trials 25000 --first --seed 761129
"$py" -B upper_search.py --max-e 72 --band 12 --trials 5000
"$py" -B three_descents.py --trials 12000
"$py" -B adversarial_family.py
"$py" -B four_parameter.py 0 32
"$py" -B four_parameter.py 33 52
"$py" -B four_parameter.py 53 65
```

[RatioBounds.lean](RatioBounds.lean) は三因子の証明の算術補題三つと、各積の二つの係数比に対する上界から有限混合の不等式を導く補題を検査する。組合せ論的な帰着や予想全体の形式化は含めていない。作業機の zsh で次のコマンドが終了コード 0 となった。mathlib のビルド済みファイルを読み取るだけでよい。

```sh
leanpkg=../mathlib-project/.lake/packages
leanlibs=$(for ldir in "$leanpkg"/*/.lake/build/lib/lean; do print -r -- "$ldir"; done | paste -sd ':' -)
env LEAN_PATH="$leanlibs" lean -j1 RatioBounds.lean
```

C ライブラリ構築後に `"$py" -B audit_extended.py --native` を実行すると、接尾部公式・四座標の集計・128 ビットで平方を比較する箇所の独立検算も再現できる。[検算記録](audit_extended.json)

## 終了時の記録

2026-11-29 13 時 13 分台（JST）の `date` で全探索ジョブの終了と記録を確認し、成果物を最終照合した。接頭部長 16 については 565 秒の打ち切りで完走記録が出なかった。接頭部長 15 まで、長さ 34 までの全順列、下降 3 の長さ 72 まで、残余単体数 10 までの各上限は完走した出力に基づく。
