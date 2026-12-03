# 原文と先行の照合記録


## 原文との照合

- 対象の arXiv 版履歴に表示されたのは、2026年11月8日投稿の v1 のみ。§7 の予想7.2は依頼文と一致する。$S_n$ は中心1個と葉 $n$ 枚の星であり、予想はすべての整数 $n\ge3$ に対する通常の支配数の等式である。[版履歴](https://arxiv.org/abs/2611.11191)／[§7](https://arxiv.org/html/2611.11191v1#S7)
- §4.4 の定理4.9は同じ式を上界とし、系4.10は漸近主項を与える。直後の本文に整数計画で求めた $3\le n\le10$ の8個の値がある。依頼記載の定義・範囲・数値に差異はなかった。[§4.4](https://arxiv.org/html/2611.11191v1#S4.SS4)

## 先行確認の経路

- Web で論文名・著者名・arXiv 番号に加え、グラフの定義を表す `domination number inclusion graph pairs triples`、`Boolean lattice 2 3 levels dominating sets exact minimum` を含む検索を行った。そこで得た Kalinowski–Leck 論文の §1 で $G_{3,2}$ と $\gamma$ の定義、定理1の等式を突き合わせた。プレプリント v1 は2023年11月9日、v2 は2024年6月22日、雑誌掲載は2024年である。[先行論文の版履歴・書誌](https://arxiv.org/abs/2311.05327)／[定理1（PDF 1頁）](https://arxiv.org/pdf/2311.05327v2#page=1)／[掲載誌](https://doi.org/10.1016/j.dam.2024.05.028)
- 被引用・同著者の続報は論文名・番号・著者名で検索した。共著者 Ana Trujillo-Negrete が参加した11月11日の後続論文も確認した。同論文の主対象は支配数2の基礎グラフである。対象論文の arXiv からリンクされる SciX、Google Scholar、Semantic Scholar では被引用一覧を取得できず、被引用件数は未確認。[関連論文](https://arxiv.org/abs/2611.15124)／[対象論文の引用索引へのリンク](https://arxiv.org/abs/2611.11191)
- 指定の GitHub 目録を開き、`Acosta`、`Hernández-Cruz`、`Trujillo`、`token graph` で照合し、GitHub を対象にした Web 検索も行った。目録で見つかった Fernandes らの項目は2トークングラフの彩色数を扱う。収穫記録が挙げた issue #991 の本文は今回の取得ではキャッシュミスだった。[指定目録](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/CONTENTS.md)／[issue #991](https://github.com/1337isnot1337/solved-conjectures/issues/991)

## 再確認手順

macOS では以下で両方の文面をブラウザに開ける。最初の文献の §7、次の文献の §1「Theorem 1」を読み、[RESULT.md](RESULT.md) の写像で頂点・隣接・$n$ の対応を確認する。

```sh
open 'https://arxiv.org/html/2611.11191v1#S7'
open 'https://arxiv.org/html/2311.05327v2#S1'
```

整数計画・全数探索・乱択探索の実行件数はいずれも0。計算探索を開始する前に停止条件が成立したため、探索スクリプトは作成していない。
