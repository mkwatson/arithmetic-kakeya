# Arithmetic Kakeya below 1.675

Mark Watson

**Abstract.** A fixed finite set of integer projections controls the number of distinct differences on every finite subset of the integer plane with exponent $4772/2849$. The proof uses a fourth line attached to a Katz–Tao corner. The direction of the last line serves as a common shift for several multiples of a reading on the first. Seven conditionally independent lines can then be recovered from eight evaluations of a polynomial in the Newton basis. At the last seven nodes, the zeros of the basis reduce the number of nonzero summands from a possible 49 to 34.

### The finite inequality

For $E\subset\mathbb Z^2$ finite, write $D(E)=\{x-y:(x,y)\in E\}$ and $vE=\{ax+by:(x,y)\in E\}$ when $v=(a,b)$. Call a vector proper if $a+b\ne0$. Put

$$
p_*=\frac{2849}{4772},\qquad \beta=\frac{1}{p_*}=\frac{4772}{2849}.
$$

**Theorem 1 (PROVED).** There is an integer $r>0$ such that, with

$$
X_r=\{(0,0)\}\cup\{(j,1-j):0\le j<r,\ j\in\mathbb Z\},
$$

every finite $E\subset\mathbb Z^2$ and every integer $M\ge0$ satisfy

$$
\left(\forall v\in X_r,\quad |vE|\le M\right)
\quad\Longrightarrow\quad |D(E)|^{2849}\le M^{4772}. \tag{1}
$$

Every nonzero vector in this list has coordinate sum one. The zero vector is harmless, since $(0,1)$ is present. The proof gives no practical value of $r$. The seven lines in the interpolation argument do not give a seven-projection bound.

**Theorem 2 (PROVED).** Let $m(N,k)$ be the least size of a finite set of nonnegative integers containing a $k$-term progression of every step $1,\ldots,N$. For a fixed integer $r>0$ and all $k\ge r$, $N\ge1$,

$$
m(N,k)\ge (2N+1)^{p_*}+k-r. \tag{2}
$$

In particular $N^{p_*}=O(m(N,k))$ as $N\to\infty$ for each such $k$.

**PROVED.** We have $\beta+1/38000<67/40$. This clears the numerical threshold in Epoch AI's question. We have no six-line graph certificate. Sections 10 and 11 give two precise obstructions to encoding one step of this proof.

## 1. The earlier exponents

Katz and Tao [1, Definition 3.1] work with a finite graph on which $x-y$ is injective. Choosing one point of $E$ above each difference reduces (1) to this case. Their projections $a+rb$ and $b$ amount to homogeneous coordinates on the space of projections. Away from the target direction, normalization by the sum of the two coefficients gives $tx+(1-t)y$.

Their $\mathrm{SD}(\gamma)$ allows a finite set of slopes depending on an arbitrarily small increase in $\gamma$. In Theorem 4.1 the advanced iteration sends the upper exponent $\gamma$ to

$$
\frac{3\gamma^2+2\gamma-2}{\gamma^2+3\gamma-2}.
$$

Write $\alpha$ for the largest real root of $\gamma^3-4\gamma+2=0$. The iteration approaches $\alpha$. In reciprocal coordinates $p=1/\gamma$ the map reads

$$
p\longmapsto p+\frac{C(p)}{B(p)},\qquad
C(p)=1-4p^2+2p^3,\qquad B(p)=3+2p-2p^2.
$$

The corner calculation below recovers this increment up to the tolerance needed to make a finite selection. At $p_*$ the numerator $C(p_*)$ is already negative.

**NUMERICAL.** The values are $\alpha\simeq1.67513087$, $\beta\simeq1.67497367$ and $p_*\simeq0.59702431$. All terminating decimals in the proof below denote exact rationals.

### The contribution of Davis

In [2, §§2–5] Cinna Davis studies near equality in the corner calculation, passes to a smaller conditional family, and lifts information about sums to the original graph. Five independent lines are recovered from six evaluations in the monomial basis. The supplement [3] gives the explicit exponent $\alpha-10^{-24000}$. These are written arguments. We cite them for comparison and use no external theorem from either account in Lean.

Both the idea of exploiting near equality twice and the decoding by successive leading coefficients come from Davis. The quantitative issue is how much information is spent in lifting. Davis passes from restricted sums to ordinary sums using popular translations and walks. Here the direction at the far end of a four-line chain supplies the translation. Its entropy after conditioning enters the bound for each successive summand.

There is a separate distinction for progressions. Davis [2, §6] obtains a factor proportional to $k$ by splitting into residue classes, at the exponent of that work. Formula (2) improves the power of $N$ for fixed sufficiently large $k$. Its dependence on $k$ is additive. We claim no uniform improvement in both variables.

## 2. Finite tests and corners

**PROVED.** We give the entropy argument of the Lean development through Section 9. All random variables have finite support. Write $H_W(U)=H(U\mid W)$, using natural logarithms. A line is a pair of real random variables $(A,D)$ such that $D$ determines $A$ on the support. Put

$$
X_t=A+tD,\qquad h=H_W(D),\qquad x_t=H_W(X_t).
$$

The condition $W$ is arbitrary. Call $p$ *available* if for every finite $F\subset\mathbb Q$ there exists a finite $S\subset\mathbb Q\setminus F$ such that for every law of $(W,A,D)$ as above and every real $m$,

$$
x_t\le m\quad(t\in S)\quad\Longrightarrow\quad ph\le m.
$$

In particular the times are chosen before the law. Availability passes to smaller exponents. Two distinct readings determine $D$, so $1/2$ is available. We may enlarge a test list by any finite set disjoint from $F$.

### Two meetings

Fix rational $s,u,v$ outside $F$ with $s\ne u,v$. We allow $u=v$. Draw two lines independently conditional on $(W,X_s)$ and set

$$
q=q(s,u,v)=H_W(X_u^1,X_v^2),\qquad \ell=2m-q.
$$

Superscripts index lines. Require the cap $m$ at $s,u,v$, so $\ell\ge0$. Append a third line by sampling afresh given $(W,X_v^2)$. Then $X_s^1=X_s^2$ and $X_v^2=X_v^3$. The conditional chain rule gives

$$
H_W(D_1,D_2)=2h-x_s,\qquad
H_W(D_1,D_2,D_3)=3h-x_s-x_v.
$$

Indeed the second draw adds $h-x_s$ and the third adds $h-x_v$. The pair $(X_u^1,X_v^2)$ is a function both of $(D_1,D_2)$ and of $(X_u^1,D_3)$. Their joint data recover all three directions. Submodularity therefore gives

$$
H_W(X_u^1,D_3)\ge h+q-x_v\ge h+x_u-\ell. \tag{3}
$$

This is the reason to maximize $q$. At a site with small $\ell$, observing the first line at $u$ reveals little about the last direction. The estimate will survive adding a fresh line through that position.

## 3. Two conditional estimates

Fix an available $0<p<1$. Write $\lambda=1-p$ and $\varepsilon=10^{-10}$. For $c\in\mathbb Q\setminus\{0\}$ define

$$
Y=X_u^1+cD_3,\qquad y=H_W(Y),\qquad b=H_{W,Y}(D_1).
$$

By (3), $y\ge h-\ell$. Also $b\ge3h-2m-y$. Indeed $D_1,Y$ give $D_3$, and then the readings of line 2 at the distinct times $s,v$ recover it.

For an observation time $r\ne s,u$ put $d=c(r-s)/(r-u)$ and $Z=X_s^2+dD_3$. Given $t\ne s,v$, set $z=v+d(t-v)/(t-s)$. The meetings give

$$
\begin{aligned}
(t-v)Z&=(s-v)X_t^2+(t-s)X_z^3,\\
(r-s)Y&=(u-s)X_r^1+(r-u)Z.
\end{aligned} \tag{4}
$$

Suppose the finitely many successor sites $(v,t,z)$ required below have scores at most $q+\varepsilon h$. Write $a=H_W(Z)$. The first identity gives $H_{W,Z}(X_t^2)\le q+\varepsilon h-a$. As $(D_2,Z)$ recovers $D_3$, availability applied to line 2 given $(W,Z)$ yields

$$
p(2h-m-a)\le q+\varepsilon h-a,\qquad
a\le R=\frac{q+\varepsilon h-p(2h-m)}{\lambda}.
$$

The second identity gives $H_{W,Y}(X_r^1)\le n=m+R-y$. Thus $pb\le n$ by availability on line 1. We can impose the same cap $n$ at any additional finite list of $r$'s outside $F\cup\{s,u\}$. This freedom permits a second use of the argument inside the conditional family.

### Selecting a site with finitely many tests

First choose the $r$-list, then for each $r$ the $t$-list. Exclude the poles and preimages of forbidden times under $t\mapsto z$. This nonconstant fractional linear map has at most one preimage per forbidden value. Take the union of the successor lists over all requested $c$'s.

For $h>0$ and $m\le2h$, start at any site and move to a requested successor only if its score exceeds the present score by more than $\varepsilon h$. Scores lie in $[0,4h]$. A tree of depth $5\cdot10^{10}$ suffices. Include in advance every branch's tests and the three coordinates of every site. The selected site may depend on the law. The union of tests does not.

## 4. What is left at near equality

Put $S=B(p)(m-ph)-C(p)h$. Eliminating $b$ from $pb\le n$ and $b\ge3h-2m-y$ gives

$$
h-\ell\le y\le h+\frac{S+\varepsilon h-\ell}{\lambda^2}. \tag{5}
$$

In particular $B(p)(m-ph)\ge(C(p)-\varepsilon)h$. At $p=1/2$ this gives $(4-2\varepsilon)h\le7m$, enough for availability of $0.57$. On $[0.57,0.596968]$, $C$ decreases, $C(p)\ge7\cdot10^{-7}$ and $B(p)\le7/2$. Hence each step gains at least $10^{-7}$. After 269,680 steps we have availability of $p_0=0.596968$. Throughout, include the previous tests. They settle $h=0$, and $m>2h$ needs no argument.

### The improved iteration

For $p\in J=[p_0,0.59702431]$ set

$$
\kappa=0.0003667,\quad F(p)=C(p)+(1-p)\kappa-\varepsilon,
\qquad T(p)=p+\frac{F(p)}{B(p)}.
$$

We shall prove that availability of $p$ implies availability of $T(p)$. Suppose $h>0$ and $ph\le m\le T(p)h$. In this range $T(p)\le0.597025$. For example $F$ is nonpositive at the right endpoint, $-F'\le3$ on $J$ and $B\ge3$.

Use the preceding construction with $c=1$ and put $e=y-h+\ell\ge0$. The identity behind (5) is

$$
\lambda\big(n-2p(h-m)\big)+\lambda e+p\ell=S+\varepsilon h.
$$

Keeping the difference $n-pb$ instead of discarding it gives

$$
\lambda(n-pb)+\lambda^2 e+(1-\lambda^2)\ell
\le S+\varepsilon h\le\lambda\kappa h. \tag{6}
$$

Thus $n-pb+0.4e\le\kappa h$. In addition,

$$
0.8h\le b\le\omega h,\qquad \omega=0.806679,\qquad n\le2b.
$$

For the lower bound use $b\ge2(h-m)-e+\ell$ and $e\le2.5\kappa h$. For the upper bound, the identity gives $p(b-2(h-m))\le\kappa h$. Now use $m\ge ph$ and $p\ge p_0$. We may therefore apply the finite selection again to line 1 given $(W,Y)$, with scale $b$ and cap $n$.

## 5. A fourth line supplies a common shift

For the moment return to an arbitrary family of scale $h$ and cap $m$, with $0<h$ and $m\le2h$. Fix $w\in\mathbb Q$ and a finite set of nonzero rational coefficients. We want one random variable $K$ for which all the sums $K+aX_w$ have small entropy. A separate coupling for each $a$ would give no estimate for the partial sums in Section 8.

Draw a fourth line, numbered 0, independently of the corner conditional on $(W,X_u^1)$, with $X_u^0=X_u^1$. Take $K=D_3$. The four lines meet successively at $u,s,v$. By conditional independence and (3),

$$
\begin{aligned}
H_W(D_0,K)
&=x_u+(h-x_u)+H_{W,X_u^1}(D_3)\\
&\ge 2h-\ell .
\end{aligned}
$$

In particular $H_W(K)=h$ and $H_{W,X_w^0}(K)\ge h-\ell$, since $D_0$ determines $X_w^0$.

For each prescribed $a$ put $L=K+aX_w^0$, $z=H_W(L)$. Choose the tests for availability at $p$ off $u,w$ and the forbidden set. For each test $t$ use

$$
c=\frac{t-u}{a(t-w)},\qquad Y_c=X_u^1+cK.
$$

The pair $X_t^0,Y_c$ recovers $L$ by the exact identity

$$
(t-u)L=a(w-u)X_t^0+a(t-w)Y_c.
$$

Request the estimates (5) for *all* these $c$'s before selecting the corner. Their common upper bound on $H_W(Y_c)$ is $\bar y=h+(S+\varepsilon h-\ell)/\lambda^2$. Thus $H_{W,L}(X_t^0)\le m+\bar y-z$. Conversely $(D_0,L)$ recovers $K$, so $H_{W,L}(D_0)\ge2h-\ell-z$. Applying availability to line 0 yields

$$
p(2h-\ell-z)\le m+\bar y-z.
$$

Solving for $z$ gives the simultaneous estimate

$$
H_W(K+aX_w^0)\le h+G(p,h,m,\ell),\qquad
G(p,h,m,\ell)=\frac{m-ph+(S+\varepsilon h-\ell)/\lambda^2+p\ell}{\lambda}.
\tag{7}
$$

The cap tests and successor lists were pooled, so the site and the law of $(W,X_w^0,K)$ are the same for every $a$. In particular we can exploit the negative coefficient of $\ell$ in $G$ separately at each evaluation time.

## 6. The cost of revealing a shift

Apply Section 5 to the conditional family at the end of Section 4. Its scale is $b$, its cap is $n$, its condition is $Z=(W,Y)$ and its requested position is the outer $w=u$. Write $r'$ for its own pair deficit, $X$ for the fresh reading at $w$, and $d=e+r'$. Here $Z$ and $W$ are carried along with the fresh draw. The law of $(W,X)$ agrees with the original law of $(W,X_w)$.

To arrange this order of choices, at each candidate outer site first form the finite inner tests with forbidden set enlarged by $s,u$. The desired position $w$ can itself be forbidden as a test. Put these tests among the extra $r$'s in Section 3. Now choose the outer site and then the inner one. At every stage there are only finitely many coefficients to handle.

### Keeping the dependence on both deficits

Write $\rho=0.02224$. Substitution into (7) gives

$$
\lambda^3G(p,b,n,r')=(4-p^2)(n-pb)+(\varepsilon-C(p))b
 -(1-p\lambda^2)r'.
$$

We claim $G(p,b,n,r')+12d\le\rho h$. Indeed on $J$,

$$
\begin{aligned}
4-p^2&\le3.64363,&\varepsilon-C(p)&\le0.0001477741,\\
\lambda^3&\ge0.0654389,&12\lambda^3&\le0.8\le1-p\lambda^2.
\end{aligned}
$$

The $r'$ terms cancel or have favorable sign. Since $0.8\le3.64363\cdot0.4$, the terms involving $n-pb$ and $e$ together cost at most $3.64363\kappa h$ by (6). The remaining comparison is

$$
3.64363\kappa+0.0001477741\omega<0.0654389\rho.
$$

Consequently we have obtained auxiliary variables $(Z,K)$ with $Z$ determining $W$, $0\le d$, $b\le\omega h$ and

$$
\begin{aligned}
H_Z(K)&=b,& H_{Z,X}(K)&\ge b-r',\\
H_W(X)-H_{Z,K}(X)&\le d,&
H_Z(K+aX)&\le b+\rho h-12d.
\end{aligned} \tag{8}
$$

For the bound on information loss, (3) implies $H_W(X)-H_Z(X)\le y-h+\ell=e$, since $X_u^1,Y$ together determine $D_3$. Revealing $K$ after $Z$ costs at most $r'$ more. The gain $12d$ in (8) will pay for both losses when we draw seven copies.

## 7. Choosing nodes and joining the laws

We need eight distinct rational times $w_0,\ldots,w_7$. Use the Newton basis and prefix lengths

$$
B_0(t)=1,\qquad B_j(t)=\prod_{l<j}(t-w_l),\qquad s_i=\min(i+1,7).
$$

Take any first time $w_0$ outside the forbidden set and include it in the cap tests. At stage $i\ge1$, for a candidate time $t$ distinct from all earlier times, request (8) for the coefficients

$$
B_0(t),\ldots,B_{s_i-1}(t).
$$

They are nonzero and involve only earlier nodes and the candidate. Section 6 gives a finite list of possible $w_i$'s by taking the outer $u$ at each site of its search tree. Extend each earlier history by its own list, adding its previous nodes to the forbidden set. Taking the union of the tests for every history gives a single finite list before the law is known. No subsequent extension changes a coefficient already requested.

### One condition for all evaluations

In this section abbreviate $X_{w_i}$ by $X_i$. For each $i=1,\ldots,7$ use (8) with parameters $b_i,d_i$ and auxiliary variables $(Z_i,K_i)$. Attach the $i$th law to the original one by drawing $(Z_i,K_i)$ given $(W,X_i)$ independently of all other data. This is possible because the marginal on $(W,X_i)$ agrees. Put

$$
U=(W,Z_1,K_1,\ldots,Z_7,K_7).
$$

The information revealed about $D$ by each new pair, given $W$ and all previous pairs, is at most $d_i$. Indeed its conditional entropy before revealing $D$ is at most $H_W(Z_i,K_i)$. After revealing $D$ it is exactly $H_{W,X_i}(Z_i,K_i)$. Their difference is bounded by (8). Hence

$$
H_U(D)\ge h-\sum_{i=1}^7 d_i. \tag{9}
$$

Fix $i$ and let $V$ omit only $K_i$ from $U$. Given $W,D$, all seven pairs are independent and $X_i$ is determined. Thus

$$
b_i-d_i\le H_{Z_i,X_i}(K_i)=H_{V,D}(K_i)
\le H_V(K_i)\le b_i.
$$

It follows that $H_V(X_i)-H_U(X_i)\le d_i$. Each upper bound on $H_{Z_i}(K_i+aX_i)$ remains true given $V$. The lower bound on the entropy of $K_i$ is where the manner of joining the laws matters.

## 8. Entropy of an evaluation

Draw seven lines $(A_j,D_j)$, $0\le j<7$, independently from the original line law conditional on $U$. Form the polynomial

$$
P(t)=\sum_{j=0}^6 B_j(t)(A_j+tD_j).
$$

At $w_i$ only the first $s_i$ terms survive. Fix $i>0$ and abbreviate $K=K_i$, $d=d_i$, $b=b_i$. Write $X'$ for a fresh reading at $w_i$ and $L$ for the sum of the first $j$ terms there. We will estimate $K+L$ given $V$.

### One more summand

Put $\Delta(Q)=H_V(Q)-H_U(Q)$. By Section 7, $\Delta(X')\le d$. Also $\Delta(L)\le jd$. Indeed the information about $K$ in the sum, given $V$, is bounded by that in the tuple of its $j$ readings. Subadditivity given $V$ and independence given $U$ bound the latter by $j\Delta(X')$.

Let $a=B_j(w_i)$. The pairs $(K+L,X')$ and $(K+aX',L)$ have the common output $K+L+aX'$. Together they determine $(K,L,X')$. Submodularity gives

$$
\begin{aligned}
H_V(K+L+aX')&\le H_V(K+L)+H_V(K+aX')\\
&\quad-H_V(K)+\Delta(L)+\Delta(X').
\end{aligned} \tag{10}
$$

To see the subtraction explicitly, the entropy of the triple is $H_V(K)+H_U(L)+H_U(X')$, since $(V,K)$ gives $U$. Bound the entropy of each pair by the sum of its marginal entropies. No independence given $V$ was used.

By (8) and Section 7 the increment in (10) is at most

$$
b+\rho h-12d-(b-d)+(j+1)d\le\rho h-4d
$$

for $0\le j\le6$. Start from $H_V(K)\le b$ and add the $s_i$ summands. Once $K$ is restored to the condition, addition of $K$ is invertible. We get

$$
H_U(P(w_i))\le H_V(K+P(w_i))\le b_i+s_i(\rho h-4d_i).
$$

Since $s_i\ge2$, this implies

$$
H_U(P(w_i))+7d_i\le\omega h+s_i\rho h. \tag{11}
$$

At the exceptional first node, $P(w_0)=A_0+w_0D_0$. Its entropy given $U$ is at most $x_{w_0}\le m$. No auxiliary pair was attached there.

## 9. Decoding and the return to sets

The polynomial $P$ has degree at most seven. Its eight evaluations at distinct nodes determine it. Since $B_6$ is monic of degree six, the coefficient of $t^7$ is $D_6$. This determines $A_6$ on the support. Subtract the whole last term and continue downwards, using the coefficient in the prescribed degree even if it vanishes. Thus the evaluations recover the seven directions.

Independence given $U$, (9) and (11) now imply

$$
\begin{aligned}
7h-7\sum_{i=1}^7d_i
&\le7H_U(D)\le\sum_{i=0}^7H_U(P(w_i))\\
&\le m+7\omega h+34\rho h-7\sum_{i=1}^7d_i.
\end{aligned}
$$

The seven lengths after the first node are $2,3,4,5,6,7,7$. This explains the coefficient 34. Each loss cancels, and division by $h$ gives the contradiction

$$
7\le0.597025+7(0.806679)+34(0.02224)=6.999938.
$$

This proves the improved iteration. Since $C$ decreases on $J$, so does $F$. Direct substitution gives $F(p_*)>0$. Starting at $p_0$, while $p<p_*$ we may increase $p$ by $F(p_*)/4$, since $B(p)\le4$. A finite number of steps and weakening at the end give availability of $p_*$. There is no passage to a limit of test sets.

### Clearing denominators

For the resulting rational list take integers $d>0,o\ge0$ and $r>0$ such that every $o+dt$ lies in $\{0,\ldots,r-1\}$. Apply availability with constant condition to $(A+oD,dD)$. Its reading at $t$ equals $A+(o+dt)D$. Its direction entropy is unchanged. For nonempty $E$ choose one $(x,y)$ per difference and sample uniformly, with $A=y$, $D=x-y$. Then $H(D)=\log|D(E)|$ and each required reading has entropy at most $\log M$. Exponentiating gives (1). The empty case is immediate.

For (2) take a minimizing set and delete its largest element $k-r$ times. Each deletion preserves all but possibly the last term of every chosen positive-step progression. Read the remaining prefixes forwards and backwards and add one constant line through a surviving value. All $r$ readings of the resulting $2N+1$ distinct directions lie in the remaining set. The same entropy bound gives its size at least $(2N+1)^{p_*}$. Restoring the deleted elements proves (2), and the stated asymptotic follows with constant one.

## 10. The certificate question

Epoch AI [4] asks for an explicit constructible graph with forcing pair $(R,T)$ and score $(m+|R|)/(n-|T|)\le67/40$. In its verifiable format, the six lines give the score and counts, the label set, grid dimensions, edge dictionaries, known vertices $T$ and reading dictionaries $R$. The grid has $n$ vertices. Nonzero edge labels count toward $m$ with their suffix multiplicities. Each initial reading uses a single vertex. By edge relations and subtraction one must recover a nonzero multiple of the difference at each new vertex modulo known vertices.

**No such certificate is supplied.** Consider the narrower problem of imposing equality of the variable $Y$ in Section 3 by projection equalities. Clear denominators and put $\delta(x,y)=x-y$, $L_t(x,y)=Hy+t\delta(x,y)$, where $H,s,v,u,c$ are integers with $Hc\ne0$ and $s\ne u$. A corner $(P_1,P_2,P_3)$ satisfies $L_s(P_1)=L_s(P_2)$ and $L_v(P_2)=L_v(P_3)$. Its key is $L_u(P_1)+c\delta(P_3)$.

**Theorem 3 (PROVED).** Fix a finite alphabet of proper labels, possibly including zero as an exception. There is a three-point integer set with distinct differences on which equality of keys cannot be represented exactly by any graph of labelled projection equalities, even with arbitrary auxiliary vertices taking values in that set and arbitrary identifications of terminals.

An edge labelled $(l,r)$ equates $lx+ry$ at its endpoints. Representation means that for each pair of corners, the given terminal assignment extends to a satisfying assignment if and only if the keys agree. Take $O=(0,0)$ and

$$
P=(a+H,a),\quad a=-u-cj,\qquad
Q=(b+Hj,b),\quad b=s-u-(s+c)j.
$$

Choose an integer $j\ne0,1$ so every nonzero label is nonzero on both points. Its value on $P$ has linear coefficient $-(l+r)c\ne0$ in $j$. On $Q$ the constant term is $(l+r)(s-u)\ne0$. Only finitely many integers are excluded. The differences are $0,H,Hj$.

The corners $(O,O,O)$ and $(P,Q,Q)$ have key zero. In an extension of this assignment replace every nonzero point by $P$, including at auxiliary vertices. This preserves every edge equality, since no proper label in the alphabet identifies a nonzero point with $O$. The second corner becomes $(P,P,P)$ of key $cH(1-j)\ne0$, a contradiction.

## 11. Direct links with unrestricted labels

**Theorem 4 (PROVED).** For the same parameters there is a single twelve-point set with distinct differences for which no conjunction of direct links represents equality of keys. Here each link equates a proper projection at any position of one corner to the same projection at any position of the other. The labels may be chosen after seeing the set.

For $k=0,1,2,3$ write $(d_1,d_2,d_3)=(k,k^2+10,k^2+20)$ and take the three points $(a_i+Hd_i,a_i)$ with

$$
\begin{aligned}
a_1&=\mathbf1_{\{k=3\}}-uk-c(k^2+20),\\
a_2&=a_1+s(d_1-d_2),\qquad a_3=a_2+v(d_2-d_3).
\end{aligned}
$$

The twelve differences are distinct. The four triples are corners with keys $0,0,0,H$. Hold the second corner fixed at $k=0$. Every proposed link must be constant at its chosen position on the first corner for $k=0,1,2$. At position one the projection has quadratic coefficient $-(l+r)c\ne0$. At positions two and three it has linear coefficient $(l+r)(s-u)\ne0$. A nonconstant polynomial of degree at most two cannot take one value at three arguments. Thus no link can occur, but the empty conjunction admits the fourth corner.

**CONJECTURAL.** The existence of a graph meeting Epoch's target is unresolved here. These two obstructions concern exact representation of one relation. They leave open the use of a subset of equal-key pairs or another forcing scheme. The full arithmetic Kakeya conjecture, with exponents arbitrarily close to one, is also beyond (1).

### References and formal scope

[1] Nets Hawk Katz and Terence Tao. [New bounds for Kakeya problems](https://arxiv.org/abs/math/0102135), §§3–4, especially Theorem 4.1.

[2] Cinna Davis. [A strict improvement in the finite-slope sum-difference problem](https://itsdavis.com/solved-conjectures/results/arithmetic-kakeya/strict/), §§2–6.

[3] Cinna Davis. [An explicit, very small gap in the sum-difference exponent](https://itsdavis.com/solved-conjectures/results/arithmetic-kakeya/gap/).

[4] Epoch AI. [The Arithmetic Kakeya Conjecture](https://epoch.ai/frontiermath/open-problems/arithmetic-kakeya), Verifiable Set-up.

Theorems 1 and 2 are in `Arithmetic.lean` and Theorems 3 and 4 in `Certificate.lean`. The historical comparisons and description of the verifier are external to the formal claims. The proofs have undergone automated checking and no human review.
