# 原文と先行の照合


定義 2.2 の条件は `rad(d)^ℓ | d`。正の約数を使い、1 を含む。補題 2.3 では、指数が ℓ 未満の素数冪の局所和も 1 になる。定義 2.4 と §3 の等式を併せると、予想 3.5 は全ての整数 ℓ≥2 と正整数 n に対する σ₍ℓ₎(n)≠2n である。n 自体が ℓ-full であるという仮定はない。

## 先行確認

- arXiv の題名・著者・番号、引用元がありそうな文言を検索した。検索語に `"2611.32068" conjecture Gaber perfect counterexample`、`"Ahmed Gaber" abundant perfect numbers l-full divisors solution conjecture`、`sum of squarefull divisors perfect numbers`、題名の完全一致、11月24日以後の著者別 arXiv 検索を含む。検索結果で本予想の解決や著者の続報は見つからなかった。[arXiv 原著](https://arxiv.org/abs/2611.32068)
- 原著からたどった Scholar・SciX・Semantic Scholar の被引用ページはキャッシュなし。OpenAlex と Semantic Scholar の書誌 API も今回の Web ツールでは取得できなかった。従って被引用件数と一覧は不明。[Google Scholar](https://scholar.google.com/scholar_lookup?arxiv_id=2611.32068)・[SciX](https://scixplorer.org/abs/arXiv%3A2611.32068)
- 指定カタログ本文で `Gaber`、`ℓ-perfect`、`l-perfect`、`restricted divisor` を照合し、一致なし。GitHub の課題検索で `"2611.32068" in:title,body,comments`、題名の完全一致、`repo:1337isnot1337/solved-conjectures Gaber in:title,body,comments` はいずれも返却 0 件。Web の GitHub ドメイン指定検索も実施した。[カタログ](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md)・[GitHub の番号検索](https://github.com/search?q=%222611.32068%22&type=issues)
- OEIS の coreful perfect は rad(d)=rad(n) を要求する別の和である。依頼元の HARVEST.md の対象項目も読み合わせた。[OEIS A307958](https://oeis.org/A307958)

## 著者の数値例

§3 には完全数の全数探索の打切り値がない。注意 3.4 を `reproduce.py` で再現した。n=1540798875 の約数を平方根まで試し割りし、対になる各約数の全指数を調べると、適格な約数は 81 個で和は 3190339023。局所和の積 37·151·393·1453 と一致する。例 2.7 の n=12、注意 3.1 の n=6、§4 の小さい数値例も照合した。命題 2.6 と定理 3.2 の局所偶奇計算には、p≤31、1≤a≤18、1≤ℓ≤8 の素数冪による実装確認を加えた。この範囲は本作業で選んだもの。[原文 §2–4](https://arxiv.org/html/2611.32068v1)

## 再現手順

この作業フォルダをカレントディレクトリにする。Python は指定の仮想環境のものを使う。以下のコマンドは順に実行できる。Python 部分は標準ライブラリのみ。大きい整数を扱う分岐探索は既設の GNU coreutils `factor` も使う。三素数定理の主検査 `check_three.py` と奇数独立検査 `odd_boxes.py` はこの外部コマンドを使わない。

```sh
P=python3
"$P" -B reproduce.py
"$P" -B interval.py 1000000 --crosscheck
"$P" -B check_three.py
"$P" -B even_three.py 81 --reduced
"$P" -B odd_boxes.py 3
"$P" -B odd_boxes.py 4
"$P" -B odd_boxes.py 5
"$P" -B odd_support.py 5 --parity --grouped
zsh check_lean.zsh
```

`check_three.py` の最終行は `TOTAL {'a': 684, 'pairs': 1195, 'boxes': 1277} hits=0`。二つの奇数五素数検査はそれぞれ 340276 節点、774190 節点で終了する。Lean は `frankl_lab` のビルド済み mathlib を LEAN_PATH で読む。Lean 4.37.0-rc1 で `TwoFactors.lean` の型検査が終了コード 0 になる。

```sh
for t in 1 2 3 4; do
  "$P" -B bounded_n.py 120 --thin "$t" > "bounded120_t${t}.log" || break
done
"$P" -B audit_ranges.py 120
"$P" -B thin_bound.py 1200
"$P" -B chains.py --bound "1$(printf '%075d' 0)"
"$P" -B exponents.py 6 12
"$P" -B smooth.py 10000 64
"$P" -B smooth.py 100000 64 --ell-max 4
```

$10^{120}$ の再現では、`t=1,2,3,4` の各ログを最後まで生成してから監査する。`audit_ranges.py` は全候補 $(\ell,t)$ と照合し、途中終了、行の欠落・重複、非ゼロ解を検出する。$10^{75}$ の `chains.py` は別の探索実装で指数が全て厚い場合を検査する。この大きさでは `thin_bound.py 1200` による下限 $n>10^{104}$ により低い指数を含む場合も起こり得ない。

古典的な $\ell=1$ を陽性対照にできる。

```sh
"$P" -B bounded_n.py 12 --ell-min 1 --ell-max 1
"$P" -B smooth.py 31 12 --ell-min 1 --ell-max 1
```

前者は $10^{12}$ 以下で 6, 28, 496, 8128, 33550336, 8589869056, 137438691328 を検出した。後者の素数・指数制限下では 6, 28, 496 が検出された。これらは予想 3.5 の量化範囲外にある。

## 大きさの上限を広げた検査

```sh
for t in 1 2 3 4; do
  "$P" -B bounded_n.py 135 --thin "$t" --small-support --factor-bits 95 > "bounded135_t${t}.log" || break
done
"$P" -B audit_ranges.py 135
"$P" -B thin_bound.py 1400 --ell 3
"$P" -B thin_bound.py 1200 --thin 3
"$P" -B thin_bound.py 1200 --thin 4
```

ループと `audit_ranges.py 135` で、$n\le10^{135}$ の全ての $(\ell,t)$ を検査・監査する。685 行、等号 0 件。`thin_bound.py 1400 --ell 3` は $\ell\ge3$ の低指数部分 $t>1$ があれば $n>7\cdot10^{135}$ となる一様下限を計算する。最後の二行は、それぞれ $t=3$ なら $n>10^{165}$、$t=4$ なら $n>10^{465}$ という $\ell\ge2$ での下限を確かめる。これらの有理数下限だけでも、$n\le10^{135}$ で低指数部分を持つ場合は $(\ell,t)=(2,2)$ に限られる。その組では 150,120,414 個の局所冪を試し、等号は 0 件だった。

同じ組を中間の上限で再計算した `"$P" -B bounded_n.py 130 --thin 2 --ell-max 2` は、50,898,060 個の局所冪で等号 0 件だった。$10^{150}$ までの探索は $\ell=2,t=1$ の行を完了する前に打ち切った。

奇数の異なる素因数がちょうど 6 個で、大きさ・指数に上限を設けない探索も実行した。`"$P" -B odd_boxes.py 6 --max-nodes 100000000` は 1 億節点の上限で終了コード 1 となった。停止した箱は、偶数の指数差を第 1 素数に割り当て、$\ell\ge11$、素数の先頭四つを $3,5,17,181$ とした枝にある。未決の枝を含むため、6 素数全体の判定は出ていない。
