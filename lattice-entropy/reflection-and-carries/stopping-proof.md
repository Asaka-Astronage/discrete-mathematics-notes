# Two necessary conditions for full stopping

Let $X_1,X_2$ be independent discrete variables of finite entropy on an abelian group, with independent copies $x_1,x_2$. For laws $A,B$, use $d[A;B]=H(A'-B')-(H(A)+H(B))/2$ with independent draws. Fix reference laws $L_1,L_2$ of finite entropy, put $h_i=H(X_i)$, $h=(h_1+h_2)/2$, $k=d[X_1;X_2]$, and set

$$
\psi(A,B)=d[A;B]+\eta\sum_{i=1}^2(d[L_i;A_i]-d[L_i;X_i]),\qquad (A_1,A_2)=(A,B).
$$

Full stopping means $k\le\psi(A,B)$ for **every pair of competitor laws**. This is (3.12) of Gowers–Green–Manners–Tao. Write $U=X_1-X_2$, $V=x_1-X_2$, $W_i=X_i+x_i$, $D_i=X_i-x_i$, $S=W_1-W_2$, $J=I(U:V\mid S)$, and $g=H(W_1)-h_1+H(W_2)-h_2-2k$. Define

$$
R_i=H(D_i\mid S)-H(W_i\mid S),\qquad
\mathfrak D=\mathbb E_s d[U\mid S=s;-V\mid S=s].
$$

Ordinary mutual information of $U,V$ is essential here. Replacing them with $2U,2V$ inside the conditional information requires injectivity of doubling.

**Proposition Z.** For $0<\eta<1$,

$$
\left(1-\frac{\eta(2+\eta)(5-\eta)}{1-\eta}\right)k\le (2+\eta)R_i\quad (i=1,2).
$$

For $0<\eta\le1/20$ the left coefficient is positive and $k\le4.4\min(R_1,R_2)$.

**Proposition Z′.** Full stopping gives $k\le\mathfrak D+\eta(H(S)-h)$. In particular a strict failure of this test rules out full stopping.

**Proof.** Corollary 4.2 of GGMT applied to $(X_1,X_2,x_2,x_1)$ and then to $(X_1,X_2,-x_1,-x_2)$ gives the two signed estimates

$$
H(S)-h\le(2+\eta)k-J,\qquad
k-\tfrac\eta2\sum_i(H(W_i)-h_i)\le H(S)-\tfrac12(H(W_1)+H(W_2)).
$$

Eliminating $H(S)$ gives $g\le2(2\eta k-J)/(1-\eta)$. Lemma 7.1 bounds the average of the two reference-distance increments for $(U\mid s,-V\mid s)$ by $H(S)-h$. For the first seat take $(Y,Z,Z')=(X_1,X_2,x_2-x_1)$ in that lemma. For the second take $(X_2,x_1,X_1-x_2)$ and condition on $-S$. Each contribution is at most $(H(S)-h_i)/2$. Applying full stopping on each positive-mass fibre and averaging proves Z′.

For Z, condition further on $D_1=U-V$. Lemma A.2 with $(U,-V)$ on each $S$-fibre bounds the mean competitor distance by $3J+2E$, where $E=H(D_1\mid S)-H(U\mid S)$. Both single marginals on a fibre coincide by exchange of $X_1,x_1$. Lemma 5.1 bounds the extra reference cost by $\eta(E+J)$, using $I(U:D_1\mid S)=E+J$ and the same equality for $V$. Independence of $W_1,W_2$ gives $H(W_1\mid S)=H(W_1)+H(W_2)-H(S)$, and $H(U\mid S)=2H(U)-H(S)$ since $S$ is a sum of two independent copies of $U$. Thus $E=R_1+g$. Combining the estimates gives

$$
k\le3J+(2+\eta)(R_1+g)+\eta(2+\eta)k.
$$

The coefficient on $J$ after substituting the upper bound for $g$ is $3-2(2+\eta)/(1-\eta)<0$. Discarding this term and exchanging the two inputs proves the general estimate. The multiplier increases up to $\eta=1/20$ on the stated interval and is less than 4.4 there. [GGMT, §§4–7 and Appendix A](https://arxiv.org/html/2311.05762v2)

### The reflection term

For independent $Y,Z,N'$, put $N=Y+Z$, $T=Y-Z$, $S'=N+N'$. By the chain rule and conditional independence of $T,S'$ given $N$,

$$
H(T\mid S')-H(N\mid S')=H(T)-H(N)+\mathbb E_t H(N'+2Z_t)-H(N'),
$$

where $Z_t$ has law $Z\mid T=t$ independently of $N'$. In characteristic two the whole defect vanishes. The converse implication fails for independent uniform inputs on the three-element group. For continuous Gaussians with positive definite covariances $A,B$, the analogous conditional covariance calculation gives $R_1=\log\det(I+AB^{-1})/2$, $R_2=\log\det(I+BA^{-1})/2$, and $(R_1+R_2)/2=k$. Each equals $k$ for equal covariances. This identity uses differential entropy.

### Three-variable version of Lemma 7.2

For an arbitrary jointly distributed triple $(T_1,T_2,T_3)$ of finite entropy, let $\delta=\sum_{a<b}I(T_a:T_b)$ and $D_c=H(T_a+T_b)-H(T_c)$ for the complementary pair $a,b$. Some ordered pair $(a,b)$ and positive-mass value $z$ of $Z=T_a+T_b$ give the competitor $A=T_a\mid Z=z$, $B=T_b\mid Z=z$ satisfying

$$
\psi(A,B)\le\delta+\tfrac{2+\eta}{3}\sum_c D_c+
\tfrac\eta3\left(\delta+\sum_{i,j}(d[L_i;T_j]-d[L_i;X_i])\right).
$$

Here $i=1,2$ and $j=1,2,3$. Apply Lemma A.2 to each pair, then average over the six orders and the sum fibres. The distance contributes at most $\delta+(2/3)\sum D_c$. For each seat Lemma 5.1 costs half a mutual information. The identity $I(T_a:Z)=H(Z)-H(T_b)+I(T_a:T_b)$ gives the additional $\eta(\delta+\sum D_c)/3$. Some fibre realizes at most the average. When the triple sums to zero all $D_c$ vanish, recovering the original lemma. [Bounded-torsion form, Lemma 5.5](https://arxiv.org/abs/2404.02244)
