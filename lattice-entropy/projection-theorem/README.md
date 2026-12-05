# Large entropy in every integer projection

For fixed $d\ge1$ and $\varepsilon>0$ there is a finite $M(d,\varepsilon)$ with the following property. Let $X$ take values in $\mathbb Z^d$, with finite Shannon entropy. Suppose $H(a\cdot X)\ge M$ for every nonzero $a\in\mathbb Z^d$. For independent copies $X_1,X_2$,

$$\Delta(X):=H(X_1+X_2)-H(X)\ \ge\ db-\varepsilon,\qquad b=\tfrac12\log 2.$$

All logarithms here are natural. The coefficient is sharp. For independent binomial coordinates with parameters $(n,1/2)$, conditioning on all but a coordinate with a nonzero coefficient bounds each projection entropy below by the entropy of one binomial. The sum has independent binomial coordinates with parameters $(2n,1/2)$, giving the limiting increment $db$. Merely spanning the ambient space permits much smaller increments, as the [thin-coordinate example](../README.md) shows.

## Proof

**Restriction to an event.** Allow an event $E$ coupled with $X$, and put $q=\Pr(E)$. For two independent copies of this coupling, condition the sum on both event indicators. For each pair, the conditional inputs are independent, so the sum entropy is at least the mean of the two input entropies. On the pair where both events occur its additional gain is $\Delta(X\mid E)$. Since $H(X)\le h(q)+H(X\mid 1_E)$, where $h$ is binary entropy, this proves

$$\Delta(X)\ge q^2\Delta(X\mid E)-h(q).$$

**A box for a finite law.** We may assume $\Delta(X)<db$. Its doubling constant is at most $2^{d/2}$. Tao's inverse theorem gives a coupling $X=U+Z$ with $U$ uniform on a progression $P$ of rank bounded in terms of $d$, and $H(Z)\le C_d$. Entropy subadditivity in both directions gives $\lvert H(X)-\log \lvert P\rvert\rvert\le H(Z)$. For $0<\delta<1/2$, the atoms of $Z$ with surprisal at most $C_d/\delta$ form a set $A$ of bounded cardinality with mass $q\ge1-\delta$. Add the boundedly many translations in $A$ as binary generators to a translate of $P$, then apply progression properization as in Tao §6. This puts $A+P$ in a 4-proper progression $Q$ of rank $r\le C(d,\delta)$ with $|Q|\le C(d,\delta)|P|$. Write its parameter box as $B=\prod_{j=1}^r[0,N_j)\cap\mathbb Z^r$, with generators $v_j$. Properness identifies both the conditional input $X\mid Z\in A$ and its two-copy sum with the corresponding box variables $T$ and $T_1+T_2$, up to translation. For any $x$, sum the bounds $\Pr(U=x-z,Z=z)\le1/|P|$ over $z\in A$. Hence $\|p_T\|_\infty\le |A|/(q|P|)$ and

$$\log |B|-H(T)\le C(d,\delta).$$

**Long directions.** Fix a large $F$. If the $v_j$ with $N_j\ge F$ fail to span $\mathbb Q^d$, some nonzero integer $a$ annihilates them. For any $z_0\in A$ the inclusion $z_0+P\subset Q$ gives at most $F^r$ possible values of $a\cdot U$. For the original, unrestricted law this implies $H(a\cdot X)\le r\log F+C_d$. A threshold greater than the uniform upper bound forces at least $d$ long directions.

**Entropy in each direction.** The entropy deficiencies $\log N_j-H(T_j\mid T_{<j})$ are nonnegative and sum to at most $C(d,\delta)$. For a long side, the probability that its realized prefix leaves entropy below $\frac12\log F$ is therefore at most $2C(d,\delta)/\log F$. Given two prefixes, the two coordinates are independent. Wang's high-entropy inequality gives a gain of $b-o_F(1)$ over their mean entropy if at least one fiber exceeds the cutoff. On every other pair the gain is nonnegative. Conditioning on both prefixes gives a lower bound for the entropy of the sum coordinate given its sum prefix. Summing by the chain rule yields $\Delta(T)\ge db-o_{d,\delta;F}(1)$, where the error tends to zero for fixed $d,\delta$. This is also the [fiber inequality](../README.md) with units changed to nats. The event bound gives $\Delta(X)\ge (1-\delta)^2(db-o(1))-h(\delta)$. Choose $\delta$ small, then $F$ large, then the projection threshold. This proves the finite case with any prescribed error.

**Passage to finite entropy.** Condition on an increasing sequence of finite sets, with omitted mass $t\to0$, and call the conditional input $X_R$. For every projection $f$,
$H(f(X))\le h(t)+(1-t)H(f(X_R))+tH(X\mid\mathrm{tail})$.
The tail term tends to zero by summability of the entropy series, uniformly in $f$. One unit of slack in the threshold suffices for all projections simultaneously. Apply the finite statement to $X_R$ and use $\Delta(X)\ge(1-t)^2\Delta(X_R)-h(t)$. This also handles infinitely supported laws.

## Scope, sources and checks

Grade B, paper proof. One independent ChatGPT mathematical review accepted the result after correction of the truncation argument and of a conditioning step in the alternative smoothing proof. The revised steps were checked against the review. The proof above uses the inverse theorem and Wang's result directly. The dependence of the threshold on dimension and error has not been bounded here. Polynomial Freiman–Ruzsa and quantitative stability remain open in this argument. Priority for the explicit projection formulation is undetermined. No Lean proof or external referee report is available.

- [Tao, Theorems 1.11 and 1.13 and §6](https://arxiv.org/abs/0906.4387) and [Wang, Theorem 1.1](https://arxiv.org/abs/2609.21459).
- [Raghavan, §5](https://arxiv.org/abs/2512.11217) motivates a dimensional estimate. [Fradelizi, Gavalakis and Rapaport](https://arxiv.org/abs/2401.15462) give related dimensional bounds under regularity assumptions.
- [Conditioning on residues and a counterexample](smoothing.md). [Threshold examples, parity and equality](examples.md).

For quantitative bounds, the initial progression in Tao’s coupling need not already be proper. Properization is used for the enlarged box $Q$. The [threshold bounds](threshold-bounds.md) track this cost and give two lower-bound constructions. The [signed stopping conditions](stopping-conditions.md) include counterexamples and separate review information.
