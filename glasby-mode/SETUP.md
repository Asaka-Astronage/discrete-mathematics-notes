# 対象と先行調査


## 命題の読み方

式 (1.4) は、正整数 $m,l$、正実数 $a$ に対し、整数 $0\le r\le m$ で
$$
G(r)=\frac{\sum_{i=0}^r(\binom mi a^i)^l}{\sum_{i=0}^r(\binom ri a^i)^l}
$$
と定める。予想 1.1(c) は「すべての正整数 $l,a$ とすべての整数 $m\ge2$ に対し、$G$ の最大を達成する添字はただ一つで、それは $h_0-1,h_0,h_0+1$ のいずれかである」。ここで $h_0=\lfloor(am+a+2)/(2a+1)\rfloor$。一意性に関する原文は “attains its unique maximum value at an index”。収穫の記録・依頼文と式、量化条件、添字の範囲は一致した。[原文 §1、式 (1.4) と予想 1.1](https://arxiv.org/html/2604.14639v1#S1)

§4 で著者が明記した計算は $1\le a\le10,1\le l\le20,1\le m\le100$ の整数格子での単峰性と対数凹性の検査。表2は各 $(l,a)$ で対数凹性が破れる最大の $m$（なければ 0）を与える。この全格子で (c) を検査したという明記はない。§4 冒頭は単峰性と対数凹性の (a), (b) の参照順が §1 と逆なので、性質そのものと §1 の番号に従った。[原文 §4 と表2](https://arxiv.org/html/2604.14639v1#S4)

## 既知の結果と後続

- $l=1$、正整数 $a$ では同じ著者の定理 1.1(b) が一意性を含む。列挙された例外ではピークが $h_0-1$ に移る。$(l,a)=(2,1)$ は対象論文の定理 1.2(b) が $\lfloor(m+2)/3\rfloor$ での一意性を与える。[旧論文](https://arxiv.org/pdf/2305.16631) ／ [対象論文](https://arxiv.org/html/2604.14639v1#Thmtheorem1.2)
- Alex Chengyu Li の公開要約は固定した $l,a$ での最大値の漸近式 (d) とピーク位置の漸近評価を述べる。全 $m$ の (c) の解決は主張していない。同ページは Zhihong Li の11月10日の2編を、それぞれ (a) の全行単峰性と (b) の最終対数凹性として紹介する。後二者の Zenodo レコード本文はこの環境では取得できなかった。[Crab Research の著者要約・後続文献欄](https://crabresearch.com/research/glasby-paseman-peaks) ／ [Zenodo (a)](https://zenodo.org/records/24098383) ／ [Zenodo (b)](https://zenodo.org/records/24098463)
- 論文番号、論文名、著者名、`Glasby Paseman Conjecture 1.1(c) peak counterexample proof unique` の組み合わせで Web と GitHub を調べた。Byun の著作一覧にも一般の (c) を解決する続報を確認できなかった。GitHub の該当 Issue #8319 は (c) 未探索と明記し、#21238 は (b) を扱う。[著者の著作一覧](https://sites.google.com/view/byunse) ／ [Issue #8319](https://github.com/the-omega-institute/trureturing/issues/8319) ／ [Issue #21238](https://github.com/the-omega-institute/trureturing/issues/21238)
- 指定の解決済み一覧の本文を `Glasby`、`Byun`、`Poznan` で照合し、いずれも該当なし。同リポジトリの Issue で `Glasby` を本文・表題・コメントまで検索し、該当なし。arXiv からの Google Scholar は 403、Semantic Scholar の引用一覧は取得できなかった。確認した公開資料の範囲では一般の (c) の解決は見つからなかった。[一覧原文](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md) ／ [GitHub Issues](https://github.com/1337isnot1337/solved-conjectures/issues?q=is%3Aissue%20Glasby)

- TrureTuring の解決記録も、対象は (d) の最大値の漸近式であり、(c) の正確な位置や一意性を扱わないと明記する。OpenAlex の DOI 照会は取得できなかった。[解決記録の対象範囲](https://www.trureturing.org/research/glasby-paseman-powered-ratio-maximum/)

## 再現コマンド

以下はこのフォルダで順番に実行できる。Python は指定の仮想環境のもので、各スクリプトは標準ライブラリだけを使う。C の篩は整数の積を一か所で広げるため `__uint128_t` 対応の C コンパイラを使う。C の実行ファイル、中間の剰余一覧、コンパイラの一時書き込みは作業フォルダの `.build` 内に置く。

```sh
PY=python3
"$PY" -B search.py --paper
"$PY" -B search.py
"$PY" -B certify.py --m-max 1000
"$PY" -B certify.py --m-min 1001 --m-max 10000
"$PY" -B certify.py --m-min 10001 --m-max 40000
"$PY" -B certify.py --m-min 40001 --m-max 75000
"$PY" -B certify.py --m-min 75001 --m-max 100000
mkdir -p .build
TMPDIR="$PWD/.build" CLANG_MODULE_CACHE_PATH="$PWD/.build" cc -O3 -std=c11 -Wall -Wextra odd_sieve.c -o .build/odd_sieve
"$PY" -B large_weights.py --m-max 1000000
"$PY" -B critical_unit.py --m-min 100001 --m-max 1000000
"$PY" -B large_weights.py --m-max 4000000
"$PY" -B critical_unit.py --m-min 1000001 --m-max 4000000
"$PY" -B fixed_weights.py --a-max 35
"$PY" -B fixed_weights.py --a-min 37 --a-max 85
"$PY" -B fixed_sieve.py --a-min 87 --a-max 255
"$PY" -B fixed_sieve.py --a-min 257 --a-max 285
"$PY" -B fixed_sieve.py --block-lift --a-min 287 --a-max 511
"$PY" -B order_two.py
"$PY" -B quartic.py
"$PY" -B stress.py
"$PY" -B phase_search.py
"$PY" -B audit.py
"$PY" -B fixed_powers.py --l-min 5 --l-max 24
"$PY" -B fixed_powers.py --l-min 25 --l-max 128
"$PY" -B unit_range.py --recheck
```

`unit_range.py --recheck` は `unit-extended.jsonl` の各区間を `critical_unit.py` で再計算し、記録との一致、最初の一般検査からの区間の連続性、全行に適用する指数上限を確認する。区間別の計算を既に再現した場合は `--recheck` を外して集計だけを実行できる。

各コマンドの標準出力が同梱の JSON または JSON Lines の記録に対応する。小さい追試なら最初の2コマンドと `certify.py --m-max 1000` までで、表2、拡張格子、有限な行範囲での全指数・全重み検査をそれぞれ試せる。完全な数値は [RESULT.md](RESULT.md) に記載した。

## 各検査の根拠

- **式 (1.4) の全項検査。** `search.py` は重み付き二項係数を $x_0=1$, $x_i=x_{i-1}(m+1-i)a/i$ の整除で生成する。$l$ 乗の累積和が全ての分子、その行の最後の累積和が行 $m$ の分母である。各 $r$ をその時点の最大と分母払いで比較し、同点添字を全て保持する。単峰性では最初の厳密下降以降の厳密上昇、対数凹性では隣接比の厳密上昇を調べる。どれも整数比較である。
- **全 $a,l$ の有限行検査。** `certify.py` は [二点への限定と指数の有限化](PARTIAL.md)で、唯一あり得る同点の差の非零を示す。大きなべきを直接作る前に、Lucas の桁積と複数の素数での剰余を用いる。剰余が 0 の場合は候補を保持する。最初の $10^5$ 行の計算は、重み1の追加証明や、三乗・四乗の特別な証明を前提にしない。
- **大規模な奇数重みの篩。** `large_weights.py` と `odd_sieve.c` は $a\ge2$ の全指数を扱う。仮に同点なら $a<s$ の奇数で、各 $p\mid a$ で $w=v_p(s^{p-1}-(s-1)^{p-1})\ge2$。実際 $l=1$ は整除式で除け、$l\ge2$ なら $w\ge l-v_p(l)\ge2$。従って $p<s\le\lceil(m_{\max}+1)/2\rceil$ のうち、$s^{p-1}=(s-1)^{p-1}\bmod p^2$ だけを出力すれば足りる。
- **C の篩の完全性。** $g$ を $p$ の原始根とする（$p-1$ の全素因数で位数を検査）。$g^p\bmod p^2$ は位数 $p-1$ なので、その全べきを列挙すると各 $r=1,\ldots,p-1$ に対して $(r+p h_r)^{p-1}\equiv1\pmod{p^2}$ となる唯一の $h_r\bmod p$ が得られる。$q_p(r)=(r^{p-1}-1)/p\bmod p$ と置くと $q_p(r)=h_r/r$。$s=r+kp$, $2\le r<p$ として両方の $p-1$ 乗を展開すると、二つが一致するのは $k\equiv r h_{r-1}-(r-1)h_r\pmod p$ のときに限る。コードはこの合同類に属する全 $s$ を列挙する。毎回 $s\le350$ のリストを独立な直接べき剰余の全列挙と照合する。
- 各 $(s,p)$ で [付値の上界](PARTIAL.md)から $2\le l\le2w$ を調べる。$p^l\mid s^l-(s-1)^l$ の場合、同じ $s,l$ で許される各素因数の最大冪 $p^e$ を $p^{el}\mid s^l-(s-1)^l$ で求める。それらの積の全正約数 $1<a<s$ が検査対象である。$s=\lfloor a(m+1)/(2a+1)\rfloor+1$ を $m$ について解くと、全範囲は $2s-3+\lceil(s-1)/a\rceil\le m\le2s-2+\lceil s/a\rceil$ となる。範囲内の全候補で隣接差の剰余を検査する。二乗・三乗・四乗を含め、この篩はそれらの個別の一意性証明に依存しない。
- **重み1の大規模検査。** `critical_unit.py` は [重み1の解析](UNIT_WEIGHT.md)で残る $m\equiv1\pmod6$, 奇数 $\sqrt{s}<l<3s$ を漏れなく調べる。二進部分の小さい行で使う `certify.py` の全指数検査はこの解析を使わない。従って両計算の間に循環はない。
- **固定重みと指数別の全行検査。** `fixed_weights.py` は [明示的不等式と剰余の持ち上げ](FIXED_WEIGHTS.md)、`order_two.py` は [位数2の場合](ORDER_TWO.md)、`quartic.py` は [四乗の場合](QUARTIC.md)の有限部分を担当する。固定重み計算の $l\le3$ の根拠は [三乗の証明](CUBIC.md) までである。四乗の証明では固定重み計算の結論を使わず、その誤差評価と桁検査のみを使う。
- **退化例と乱択。** `stress.py` の種は 260414639。奇素数重み12種と指数 $3\le l\le32$ で、$p\nmid l$ かつ非自明な根のある組を用いる。$F_i=\binom si^l-\binom{s-1}i^l$、$T=p^l$ とし、$h=\min(p-1,4)$ 項の $\sum_{i=1}^h F_i T^{i-1}$ が $T^h$ で割れるように $s$ を持ち上げる。$i!$ は $p$ の単元で、法 $p$ での導関数は $l(s^{l-1}-(s-1)^{l-1})\ne0$ なので各桁は一次合同式で決まる。生成後にこの高い整除性を再検査し、次の項以降を使い必要条件の破れを厳密に確認する。同じ剰余類の二つの代表（一つは乱択）と対応する全 $m$ を使った。$a=1$ では $2,3,10$ の冪の前後および乱択した $s$、$m=3s-1-\delta$ ($\delta=1,2,3$)、小指数・$s$ 付近とその近傍・$s^2$ 等の指数を用いた。ここも検査結果は整数の剰余で確定した。

- **境界近傍の探索。** `phase_search.py` は [重み1の同点の漸近必要条件](PHASE.md) に近い奇数指数の前後を探す。種は1463901で、候補の生成に浮動小数と80桁の十進演算を使う。採用した候補は各々、同点を表す整数の剰余が非零となる素数で判定する。
- **独立検算。** `audit.py` では定義どおりの二項和を標準ライブラリの `comb` と `Fraction` で作り、探索の高速化に用いた式と照合する。乱数は使わない。
- **指数を固定した有限性。** `fixed_powers.py` は、指数ごとに法65537で線形条件の階数と二多項式の最大公約数を計算する。候補の線形結合の種を固定し、得た証明書を整数の剰余で検証する。[有理数体への持ち上げと終結式](FIXED_POWERS.md)

## 実行条件についての記録

指定の仮想環境を使用し、追加パッケージは導入していない。初回の C 篩は出力をパイプで Python に渡したため、他の2本の計算と合わせ一時的に4プロセスが重なり得た。この初回試行は中断した。当時の実働コア数は測定していない。採用した篩は C が作業フォルダ内の一時ファイルへの書き出しを終えてから Python が読み、両者の計算を直列化して再実行した。

## 時刻と検算

時刻は全て2026年11月29日の JST。22:10:58 に着手し、原文と後続を照合した後、22:13 に原論文の表2の再現が完了した。22:20 に拡張格子の全項検査、22:31 に最初の10万行の全指数・全重み検査、23:20 に重み2以上の400万行の篩が完了した。提案した二点以外での最大を先に排除できたので、広域探索では残る一組の同点に計算を集中した。23:30 以降は証明書、完了区間、独立検算および再現手順を取りまとめた。

最終確認では、原論文の表、最初の1,000行、境界指数付近の乱択探索、独立検算を再実行した。さらに $m\le1000$, $a\ge2$ の整除条件後の個別検査230件を、小さい指数の直接列挙および C 篩の双方で照合した。固定重み5種では一桁ずつの持ち上げと複数桁をまとめる持ち上げが同じ剰余類を排除した。

23:40:26 の最終集計で、追加の重み1の記録は $m=200,000,000$、追加の奇数重みの記録は $a=511$ まで連続していることを確認した。計算途中の区間は結果に含めていない。
