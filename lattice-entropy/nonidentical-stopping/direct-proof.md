# Direct two-marginal heavy-atom estimate

This gives a second proof of the heavy-atom step in the [gap theorem](README.md). Translate a largest atom of each marginal to zero, write $t_i=1-p_i^*\le0.1$, and let $\nu_i$ denote the law conditional on a nonzero value. Assume $t_1\ge t_2$ and $t_1>0$. Write $I_i=\mathbf1_{X_i\ne0}$, $s=t_1+t_2-2t_1t_2$, and $B=X_1-X_2$.

On the branch with two nonzero draws, the difference entropy is at least the larger of $H(\nu_1),H(\nu_2)$. The four branches give
$$H(B\mid I_1,I_2)\ge t_1(1-t_2/2)H(\nu_1)+t_2(1-t_1/2)H(\nu_2).$$
For $g=\mathbf1_{B\ne0}$ let $c$ be the probability of equality given two nonzero draws. Then $\Pr(g=1)=q=t_1+t_2-(1+c)t_1t_2$, and $I(g;I_1,I_2)=h(q)-t_1t_2h(c)$. As $s\le q\le0.2$, data processing gives $I(B;I_1,I_2)\ge h(s)-t_1t_2\log2$. Terms multiplied by $t_i=0$ are omitted. Since $H_i=h(t_i)+t_iH(\nu_i)$ and $1-t_j/2>5/9$, it suffices to prove
$$A=h(s)-t_1t_2\log2-(5/9)(h(t_1)+h(t_2))>0.$$

Set $L=\log(1/t_1)\ge\log10$. For $t_2\le t_1^2$, use $h(s)\ge h(t_1)$ and $h(t_2)\le t_1^2(2L+1)$. This gives $A/t_1\ge (4/9-10t_1/9)L-5t_1/9-t_1^2\log2\ge L/3-0.063>0$. For $t_1^2<t_2\le t_1$, use $h(t_2)\le h(t_1)$, $h(t_2)<t_2(2L+1)$, and concavity:
$$h(s)-h(t_1)\ge t_2(1-2t_1)\log((1-s)/s)\ge0.8t_2(L-\log2.5).$$
Substitution gives $A/t_2\ge0.8(L-\log2.5)-(2L+1)/9-0.1\log2>0$. Thus $H(B)>5(H_1+H_2)/9$, violating the point-mass comparison. This proof treats arbitrary independent marginals with finite entropy, including a single deterministic marginal.
