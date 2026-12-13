# Two inequalities for locally coloured rooted forests

[Typeset PDF](output/pdf/KimPark42.pdf) · [Lean theorem](KimPark42.lean) · [Review guide](LEAN-REVIEW.md)

**Abstract.** We prove the two strict inequalities in Conjecture 4.2 of Eunmi Kim and Seonjeong Park [1]. The comparison is between trees on $`n`$ vertices and forests on $`n-1`$ vertices. A finite calculation covers the first 1024 coefficients. For each later coefficient we build a separate implicit function from the earlier counts. A sign estimate on the two sides of a real cut then gives both inequalities, with constants independent of the colour count. The accompanying Lean 4 proof starts with the isomorphism classes and includes the finite arithmetic and complex analysis.

**The objects.** Fix $`m`$ colours. The edges of a finite rooted tree are directed from each parent to its children. An isomorphism may permute the $`m`$ colours on the outgoing edges at each parent, independently at different parents. The same permutation acts on all outgoing edges of a given parent. Siblings have no prescribed order. A forest is an unordered family of such trees. Let $`t_n=t_n^{(m)}`$ and $`f_n=f_n^{(m)}`$ count tree and forest classes on $`n`$ vertices. In particular $`f_0=1`$.

**Theorem.** For every integer $`m\ge 3`$,

```math
\begin{array}{rcll}
 t_n &<& 3 f_{n-1} &\quad (n\ge 1),\\[2pt]
 t_n &>& 2 f_{n-1} &\quad (n\ge 12).
 \end{array}
```

The lower threshold is best possible uniformly in $`m`$.

At $`m=3`$ the change of sign is visible in two consecutive rows.

```math
\begin{array}{c|rr|r}
 n& f_{n-1}&t_n&t_n-2f_{n-1}\\\hline
 11&17\,200&34\,395&-5\\
 12&61\,403&123\,998&1\,192
\end{array}
```

**Removing the root.** Each colour at the root indexes a forest consisting of the subtrees whose first edges have that colour. Empty forests are allowed. The resulting $`m`$ forests form a multiset. Two indexed families give the same multiset precisely when some bijection matches equal entries, as one sees by matching the fibres over each entry. Applied first to the colours and then to the children, this gives exactly the local isomorphism relation. Conversely, any multiset of $`m`$ forests can be attached to a new root. This establishes a weight-preserving bijection after the weight of the root is removed.

Let $`h_{j,k}`$ count multisets of exactly $`j`$ possibly empty forests of total size $`k`$, always using the same cap $`m`$ at descendants. Put $`h_k=h_{m,k}=t_{k+1}`$. We shall prove $`h_k<3f_k`$ for $`k\ge0`$ and $`h_k>2f_k`$ for $`k\ge11`$.

**Why an analytic argument helps.** Root removal turns the question into a comparison of two multiset counts. The resulting recurrences involve products, so bounds on the individual counts do not immediately give their ratio. Instead we recover both counts from the same implicit function. The sign of one imaginary part then controls each comparison.

> **Lean modules**  Colours, KimPark42.  Main declaration `KimPark.conjecture42`.

## 1. A marked multiset and the two recurrences

Give each object type a nonnegative integer weight. Suppose there are $`a_s`$ types of weight $`s>0`$. For a multiset $`M`$ of total weight $`k`$, choose a type $`A`$ of positive weight $`s`$ present in $`M`$, a rank $`i`$ from $`1`$ to its multiplicity in $`M`$, and one of $`s`$ units. The number of choices is

```math
\sum_{A\in\mathrm{supp}(M)}\operatorname{mult}_M(A)\,\operatorname{wt}(A)=k.
```

Remove $`i`$ copies of $`A`$. The remaining multiset has weight $`k-is`$, and its cardinality has dropped by $`i`$. Retaining $`i`$, the type and the chosen unit makes the operation reversible, even when the remaining multiset contains further copies of $`A`$.

In a forest the object types are trees and there is no cardinality constraint. At a root the types are forests and the cardinality is fixed. Consequently, for $`k>0`$,

```math
kf_k=\sum_{i=1}^k\sum_{s=1}^{\lfloor k/i\rfloor}
                s\,h_{s-1}\,f_{k-is}, \tag{1}
```

```math
k h_{j,k}=\sum_{i=1}^{\min(j,k)}\sum_{s=1}^{\lfloor k/i\rfloor}
                s\,f_s\,h_{j-i,k-is}. \tag{2}
```

There is one empty forest and precisely one way to choose $`j`$ empty forests, so $`f_0=h_{j,0}=1`$. The same bijection proves finiteness by induction. In positive degree the marked family maps onto the unmarked one. Its pieces consist of finitely many choices from earlier degrees, with $`f_k`$ determined before $`h_{j,k}`$. Weight zero contributes no marked unit.

**Comparison.** Define a formal upper table, denoted by $`\infty`$, by dropping the cardinality constraint on nonempty groups. Use (1) and replace (2) by

```math
k h_k^{(\infty)}=\sum_{i=1}^k\sum_{s=1}^{\lfloor k/i\rfloor}
                   s\,f_s^{(\infty)} h_{k-is}^{(\infty)}.
```

Only a finite prefix of this table will be needed. Given two caps $`a\le b`$, simultaneous induction in $`k`$ compares first the forest rows and then all group rows $`j\le a`$, $`j'\le b`$ with $`j\le j'`$. The summands are nonnegative, the smaller summation range is contained in the larger, and $`j-i\le j'-i`$. The same argument compares every finite row to the unrestricted row.

**The initial degrees.** We verify the two claims up to $`k=1023`$ for $`m=3,\ldots,7`$. For all $`m\ge8`$ the checked inequalities are the stronger pair

```math
h_k^{(\infty)} < 3 f_k^{(8)},\qquad
 2 f_k^{(\infty)} < h_k^{(8)}\quad (k\ge11\text{ for the latter}).
```

Section 10 explains how the kernel checks the recurrences and comparisons using integer arithmetic.

> **Lean modules**  Bags, Recurrence, FullRange, KimPark42.

## 2. Uniform bounds from earlier coefficients

Fix a target degree $`k\ge1024`$, write $`N=k-1`$, and assume the inequalities in all smaller degrees. In particular $`h_s<3f_s`$ for $`s\le N`$. Let $`T_s=h_{s-1}`$ for $`s\ge1`$. This section bounds four finite sums built from the known coefficients.

**A weighted prefix bound.** Put $`b=1/10`$, $`U_d=\sum_{s=0}^d f_s b^s`$ and $`V_d=\sum_{s=0}^d h_s b^s`$. Then $`V_d\le3U_d-2`$. Divide (1) by its degree $`n`$, discard the factor $`s/n\le1`$, and sum for $`1\le n\le d+1`$. Writing $`n=is+t`$ gives $`s-1,t\le d`$ and $`is\ge i+s-1`$. Enlarging the three ranges independently gives

```math
U_{d+1}\le 1+\Big(\sum_{i\ge1} b^i\Big)V_d U_d
           =1+\tfrac19 V_d U_d.
```

Starting at $`U_0=1`$, the bound $`1+1.75(1.25)/9<1.25`$ proves $`U_d\le1.25`$ up to $`d=N`$. Thus for either $`a_s=f_s`$ or $`a_s=T_s`$ we have $`\sum_{s=1}^N a_s b^s\le1.25`$, using $`b V_N`$ for the tree row.

For $`i\ge2`$ define $`A_i(a,z)=\sum_{s=1}^N a_s z^{is}`$. Set

```math
R(z)=\sum_{i=2}^{k}\frac{A_i(T,z)}i,\qquad
 S(z)=\sum_{i=2}^{m}\frac{A_i(f,z)}i,\qquad \Theta=z\frac{\mathrm{d}}{\mathrm{d}z}.
```

At $`x=.248`$ the following bounds hold. All terminating decimals used as bounds are exact rationals.

```math
\begin{array}{c|rrrr}
 &R(x)&S(x)&\Theta R(x)&\Theta S(x)\\\hline
 \text{upper bound}&.0395&.0418&.093&.104
\end{array} \tag{3}
```

**Justification.** Use the unrestricted table in the box $`i\le24`$, $`s\le40`$ and extend the inner box to its full size. This gives an upper bound there by Section 1. Any term outside this box has weight at most $`s a_s x^{is}`$. Since $`is\ge2s+i-2`$, this is bounded by

```math
a_s b^s\,\big[s(.625)^s(.5)^{i-2}\big]\, (.5)^{i-2}.
```

The bracket is at most $`10^{-6}`$. Indeed $`s(.625)^s\le1`$ and decreases for $`s\ge2`$, with $`41(.625)^{41}<10^{-6}`$, while $`(.5)^{23}<10^{-6}`$. The entire remainder is at most $`2(1.25)10^{-6}`$. This proves (3) by finite rational arithmetic.

Using the cap-three table with $`s\le4`$ and $`i\le7`$ for lower bounds gives

```math
\begin{aligned}
 R(.243)&\ge.0375,& A_2(f,.243)&\ge.067,\\
 A_3(f,.243)&\ge.014,& A_2(f,.238)&\ge.056 .
\end{aligned} \tag{4}
```

Including the tail allowance, the four upper estimates in the order of (3), rounded upwards to six decimal places, are

```math
.039418,\quad .041678,\quad .092580,\quad .102503.
```

The lower sums use $`T_1,\ldots,T_4`$ and $`f_1,\ldots,f_4`$ at $`m=3`$. Additional terms can only increase the values in (4).

> **Lean modules**  Growth, Tail, Exact, Rational, Certify.

## 3. A finite equation for a single target degree

Keep $`k`$, $`N`$, $`m`$ and the polynomials of Section 2 fixed. For a list of weights $`W=(W_i)_{i\ge1}`$ let $`C_0=1`$ and define $`C_j`$ by

```math
j C_j(W)=\sum_{i=1}^j W_i C_{j-i}(W).
```

Equivalently, $`C_j`$ is the coefficient of $`q^j`$ in $`\exp(\sum_{i\ge1} W_i q^i/i)`$, by formal differentiation in $`q`$. Along any differentiable change in the weights,

```math
\dot C_j=\sum_{i=1}^j \frac{\dot W_i}{i} C_{j-i}. \tag{5}
```

This also follows by differentiating the finite recurrence and interchanging two triangular sums.

Use $`W_1=\mathrm{e}^y`$ and $`W_i=1+A_i(f,z)`$ for $`i\ge2`$. Write $`G_j(z,y)=C_j(W)`$ and

```math
\Phi(z,y)=R(z)+zG_m(z,y).
```

Every function here is entire in its arguments. Since $`\Phi(0,y)=0`$ and $`\Phi_y(0,0)=0`$, there is a unique holomorphic germ $`L`$ at zero satisfying $`L=\Phi(z,L)`$ and $`L(0)=0`$. Put

```math
F(z)=\exp L(z),\qquad H_j(z)=G_j(z,L(z)),\qquad H=H_m.
```

**Coefficient identity.** For every $`0\le n\le k`$ and $`0\le j\le m`$,

```math
[z^n]F=f_n,\qquad [z^n]H_j=h_{j,n}. \tag{6}
```

At zero all $`W_i=1`$, so $`C_j=1`$. For $`n>0`$ differentiate first $`F`$ and then $`H_j`$, using (5) along the germ. With $`B_i(z)=W_i(z,L(z))`$ this gives

```math
\Theta F=\sum_{i=1}^k\frac{\Theta E_i}{i}F,\qquad
 \Theta H_j=\sum_{i=1}^j\frac{\Theta B_i}{i}H_{j-i},
 \qquad E_1=zH,\quad E_i=A_i(T,z)\ (i\ge2).
```

For each $`i\ge2`$, a term of positive degree $`is\le n`$ has $`s\le\lfloor k/2\rfloor\le N`$. Thus every needed substituted coefficient is present. The factor $`\Theta/i`$ multiplies it by $`s`$ and kills any constant term.

By induction all needed coefficients of $`E_1`$ are known from smaller degrees. The first product equation gives (1) in degree $`n`$, hence $`[z^n]F=f_n`$. Now $`B_1=F`$ is known through degree $`n`$. The second equation gives (2), proving (6).

The truncation is the reason this argument needs no convergence hypothesis on the counting series. Only $`[z^k](H-2F)`$ and $`[z^k](3F-H)`$ remain to be estimated.

> **Lean modules**  Cycle, Poly, Seed, Jet, Germs.

## 4. Bounds uniform in both indices

Let $`z=rw`$, $`|w|=1`$, $`0\le r\le x=.248`$, $`y=u+\mathrm{i} v`$ and $`u\le.675`$. The recurrence for $`C_j`$ has nonnegative coefficients. Hence $`|G_j(z,y)|\le G_j(r,u)`$ and the same domination holds for $`\Phi`$ and its $`y`$-derivatives. The real majorants increase with $`r`$ and $`u`$.

**The cycle polynomials.** If $`W_i\ge1`$ then $`C_j`$ increases with $`j`$. Indeed $`C_j`$ is the sum of coefficients through degree $`j`$ of $`\exp(\sum_{i\ge1}(W_i-1)q^i/i)`$, since the removed factor is $`(1-q)^{-1}`$. For $`u\ge0`$ and $`1\le j\le m`$ this yields

```math
\mathrm{e}^u\le G_j(r,u)\le\exp(\mathrm{e}^u-1+S(r)).
```

Only $`i\le j`$ need be retained inside this exponential. When $`u<0`$, replacing the weights for $`i\ge2`$ by 1 gives the lower bound $`\sum_{s=0}^j(\mathrm{e}^u-1)^s/s!\ge\mathrm{e}^u`$ by pairing consecutive terms starting at degree two. Thus $`\Phi(r,u)\ge r(1+u)`$ for all real $`u`$.

Since $`\mathrm{e}^{.675}<1.965`$ and $`\exp(.965+.0418)<2.75`$, all $`|G_j|`$ for $`0\le j\le m`$ are at most $`2.75`$. We have $`|\Phi(z,y)|\le.0395+.248(2.75)<.73`$. For $`u\le0`$ the improved bound is $`.0395+.248\,\exp(.0418)<.30`$.

**Derivatives.** Write $`D=\Phi_y`$, $`Q=\Phi_{yy}`$, $`E=\mathrm{e}^y`$. Equation (5) gives

```math
D=zE G_{m-1},\quad Q=D+z E^2 G_{m-2},\quad
 \Phi_{yyy}=D+3z E^2 G_{m-2}+z E^3 G_{m-3}.
```

The preceding bounds give $`|Q|\le4`$ and $`|\Phi_{yyy}|\le15`$. Also

```math
|\partial_zG_j|\le2.75\,\Theta S(x)/x,\qquad |R'(z)|\le\Theta R(x)/x.
```

Consequently $`|\Phi_z|\le .093/x+2.75(1+.104)<3.5`$ and $`|D_z|\le1.965(2.75)(1+.104)<6`$.

**Angular estimates.** Set $`d=|w-1|`$. For every integer $`a\ge1`$, $`|w^a-w|\le a d`$. Since $`R`$ starts in degree two,
$`|R(rw)-wR(r)|\le (r/x)\Theta R(x)d`$. Integrate the derivative bound for $`G_j`$ along the chord from $`r`$ to $`rw`$. Factoring the initial $`z`$ out of each remaining term yields

```math
\left|\Phi(rw,y)-w\Phi(r,y)\right|\le .67 r d,\qquad
 \left|D(rw,y)-wD(r,y)\right|\le .67 r d. \tag{7}
```

The two constants before rounding up are at most $`.093/x+2.75(.104)`$ and $`1.965(2.75)(.104)`$.

**Taylor estimates.** Integrating the second and third derivative bounds along a vertical segment gives

```math
\begin{aligned}
 |\Phi(r,y)-\Phi(r,u)-\mathrm{i} vD(r,u)|&\le 2v^2,\\
 |D(r,y)-D(r,u)-\mathrm{i} vQ(r,u)|&\le 7.5v^2 .
\end{aligned}
```

The same error estimates hold for real increments within the stated domain, with $`v^2`$ replaced by the squared increment. For $`v\ge0`$, integrate $`D(r,u)-7.5t^2\le\operatorname{Re} D(r,u+\mathrm{i} t)\le D(r,u)`$ from $`0`$ to $`v`$. This gives

```math
vD(r,u)-2.5v^3\le\operatorname{Im}\Phi(r,y)\le vD(r,u).
```

> **Lean modules**  Cycle, Variation, Seed, Limits, Sensitivity, Taylor.

## 5. Finding a real tangency

On the real axis $`\Phi(r,u)`$ is convex in $`u`$ for $`r\ge0`$. For $`u\ge.55`$, putting $`E=\mathrm{e}^u\ge1.73`$ gives

```math
G_m(r,u)\ge G_3(r,u)\ge (E^3+3E+2)/6>2.
```

Thus $`\Phi_r\ge2`$ and $`D_r\ge1`$ there. For $`r\ge.234`$ as well, the derivative formulas and $`m\ge3`$ give

```math
Q(r,u)\ge r(E^2+E^3)>1.05,\qquad
 Q(r,u)\ge D(r,u)+r E^3>D(r,u)+1.2. \tag{8}
```

In particular $`Q\ge2.2`$ wherever these conditions hold and $`D\ge1`$.

**The slope crosses one.** For each $`r\in[.238,.243]`$ there is a unique $`l(r)\in[.58,.625]`$ with $`D(r,l(r))=1`$. By monotonicity and (8) it suffices to check the two endpoints. The upper estimate of Section 4 and the lower bound for $`A_2`$ give

```math
\begin{aligned}
 D(.243,.58)&\le .243\,\mathrm{e}^{.58}\exp(\mathrm{e}^{.58}-1+.0418)<1,\\
 D(.238,.625)&\ge .238\,\mathrm{e}^{.625}(\mathrm{e}^{1.25}+1.056)/2>1 .
\end{aligned}
```

Here $`G_{m-1}\ge G_2=(E^2+W_2)/2`$. The function
$`M(r)=\Phi(r,l(r))-l(r)`$ is the minimum of $`\Phi(r,u)-u`$ over real $`u`$. Evaluating each minimum at the other's minimizer gives $`|M(r)-M(s)|\le3.5|r-s|`$.

**Opposite signs.** Every term of $`R,S`$ has degree at least two. With $`a=.238/.248`$ this gives

```math
\Phi(.238,.59)\le .0395 a^2+.238\exp(\mathrm{e}^{.59}-1+.0418 a^2)<.59 .
```

At $`.243`$ combine (4) with the full three-group polynomial to get

```math
\Phi(.243,u)\ge B(\mathrm{e}^u),\qquad
 B(E)=.0375+\frac{.243}{6}\left(E^3+3(1.067) E+2(1.014)\right)
```

for $`u\ge.58`$. Write $`c=1.844<\mathrm{e}^{.612}`$. Since $`E\ge c(1+u-.612)`$ and $`B`$ is convex and increasing on $`E\ge0`$,

```math
B(E)-u\ge B(c)+cB'(c)(u-.612)-u>0.
```

Indeed $`cB'(c)>1`$ and the affine lower bound exceeds $`.0006`$ at $`.58`$. Thus $`M(.238)<0<M(.243)`$. The intermediate value theorem yields

```math
\boxed{\Phi(\rho,\ell)=\ell,\quad D(\rho,\ell)=1,\quad
         .238\le\rho\le.243,\quad .58\le\ell\le.625.} \tag{9}
```

Moreover $`\Phi(\rho,u)>u`$ for $`u\ne\ell`$ by convexity and strict curvature in a neighbourhood of $`\ell`$.

**Checking the decimals.** For the positive exponential arguments $`x<2`$ above one may use the rational enclosure

```math
\sum_{j=0}^{18}\frac{x^j}{j!}\le\mathrm{e}^x\le
 \sum_{j=0}^{18}\frac{x^j}{j!}+\frac{x^{19}}{19!}\frac{1}{1-x/20}.
```

The ratios after the first omitted term are at most $`x/20`$. For a nested exponential, use monotonicity at the enclosed endpoints.

> **Lean modules**  Limits, Bend.  Numerical cross-checks in `certificate.py`.

## 6. Which roots can obstruct continuation?

Write $`z=rw`$ with $`|w|=1`$, $`0<r\le\rho+.005\le.248`$ and $`d=|w-1|`$. Consider any solution $`y=u+\mathrm{i} v`$ of $`y=\Phi(rw,y)`$ subject to $`u\le\ell+.05\le.675`$. Then

```math
|y|\le\Phi(r,u)\le.73,\qquad -.30\le u.
```

For the second bound use the improved estimate of Section 4 when $`u\le0`$.

**Localisation.** Call a root near if $`u\ge\ell-.03`$. Every root with $`D(r,u)\ge1`$ is near, in particular any multiple root since $`|D(rw,y)|\le D(r,u)`$. Indeed, (8) and the bound on $`D_r`$ give

```math
D(\rho+.005,\ell-.03)\le 1+6(.005)-1.05(.03)<1 .
```

For a near root, $`u\ge.55`$ and $`|u-\ell|\le.05`$. The real Taylor estimate at (9) gives $`\Phi(\rho,u)\le u+2(u-\ell)^2`$. If $`r\le\rho`$, the lower bound $`\Phi_r\ge2`$ therefore implies $`2(\rho-r)\le2(u-\ell)^2`$. In either case $`r\ge\rho-.0025>.234`$. We obtain

```math
\begin{aligned}
 0\le\Phi(r,u)-u&\le 3.5(.005)+2(.05)^2\le .025,\\
 v^2&\le (u+.025)^2-u^2<.19^2,\\
 |D(r,u)-1|&\le 6(.005)+4(.05)=.23 .
\end{aligned}
```

Hence $`|\Phi(r,y)-y|\le.025+.23(.19)+2(.19)^2<.15`$. By (7),

```math
.55d\le |y|d \le .15+.67rd,\qquad\text{so}\quad d<.5 . \tag{10}
```

Thus for $`d\ge.5`$ all considered roots are simple and satisfy $`u<\ell-.03`$.

**The upper sector.** Suppose $`d\le.5`$ and $`\operatorname{Im} w\ge0`$. Then $`1-\operatorname{Re} w=d^2/2\le.25d`$ and $`\operatorname{Im} w=d\sqrt{1-d^2/4}\ge.96d`$. For $`d>0`$ and $`-.30\le u\le.675`$, (7) gives $`\operatorname{Im}\Phi(rw,u)\ge(.96\cdot.7-.67)rd>0`$. In particular a real root is impossible there.

For a near root, $`\operatorname{Re}\Phi(r,y)\ge u-2v^2\ge.47`$ and $`|\operatorname{Im}\Phi(r,y)|\le.73`$. On taking imaginary parts in (7) we obtain

```math
v-\operatorname{Im}\Phi(r,y)\ge\big(.96(.47)-.25(.73)-.67(.248)\big)d\ge.09d .
```

If $`v>0`$, the lower estimate for $`\operatorname{Im}\Phi`$ in Section 4 now gives

```math
D(r,u)\le 1+2.5v^2 . \tag{11}
```

This bound also holds on the positive ray $`w=1`$ for near roots with $`v>0`$.

> **Lean modules**  RootEstimates.  In particular `Near.sector`, `Near.up` and `Near.imSlope`.

## 7. Selecting a single root off the positive ray

Use the two closed regions

```math
U=\{y:u\le\ell\},\qquad V=\{y:u\le\ell+.05,\ v\ge0\}.
```

**Boundary and simplicity.** In the upper sector $`d\le.5`$, $`\operatorname{Im} w\ge0`$, every root in $`V`$ with $`v>0`$ is interior and simple. A root on $`u=\ell+.05`$ would be near. At $`r=\rho`$, $`D(\rho,a)\ge1`$ for $`a\ge\ell`$, so (8) gives $`Q(\rho,a)\ge2.2`$ there. Thus

```math
D(r,u)\ge1+2.2(.05)-6(.0025)>1+2.5(.19)^2 ,
```

contradicting (11). If $`D(rw,y)=1`$, again the root is near and $`D(r,u)\ge1`$. As $`Q(r,u)\ge2.2`$, Taylor's bound gives

```math
\operatorname{Re} D(r,y)\ge1-7.5v^2>.72,\qquad
 \operatorname{Im} D(r,y)\ge v(2.2-7.5v)>0 .
```

Then (7) gives $`\operatorname{Im} D(rw,y)\ge(\operatorname{Re} w)\operatorname{Im} D(r,y)+(.96(.72)-.67r)d>0`$, a contradiction.

**Propagation principle.** Let $`z`$ vary continuously over a connected metric space. Suppose that in a fixed closed region all roots are uniformly bounded, interior to the region and simple. Having exactly one such root is an open and closed condition. Indeed the implicit function theorem continues any simple interior root locally and gives local uniqueness. At a parameter with just one root, extra roots at parameters converging to it would have a convergent subsequence, necessarily converging to that root, contradicting local uniqueness. Conversely a limit of parameters with one root has at least one by compactness. Two distinct roots there would both persist. This proves the principle.

For $`|z|=r<\rho`$ any root in $`U`$ satisfies $`|y|\le\Phi(r,\ell)<\ell`$ and $`|D(z,y)|\le D(r,\ell)<1`$ by Section 5. At $`z=0`$ only $`y=0`$ occurs. Hence the germ $`L`$ extends holomorphically to this disk. For $`d\ge.5`$, (10) allows propagation in $`U`$ along each ray from $`\rho/2`$ to every $`0<r\le\rho+.005`$.

**Matching in the sector.** For $`d\le.5`$, $`\operatorname{Im} w>0`$, the inner solution has $`v>0`$. Indeed $`\operatorname{Im}\Phi(rw,u)>0`$ and $`|\Phi(rw,y)-\Phi(rw,u)|\le D(r,\ell)|v|`$ rule out $`v\le0`$. Conversely, if $`r\le\rho`$, any root in $`V`$ with $`v>0`$ has $`u\le\ell`$, even for $`w=1`$. Otherwise $`0<\delta=u-\ell\le.05`$, and Section 6 gives $`\rho-r\le\delta^2`$, $`|y|-u\le2\delta^2`$. Thus $`v^2\le3\delta^2`$ since $`|y|+u\le1.5`$. Now

```math
1+2.2\delta-6\delta^2\le D(r,u)\le1+7.5\delta^2 ,
```

which is impossible. For $`\operatorname{Im} w>0`$ real roots are excluded in $`V`$, so uniqueness at $`\rho/2`$ propagates along the ray. At $`d=.5`$ the two selections agree by (10).

> **Lean modules**  RootEstimates, Propagation, Radial.

## 8. The discontinuity across the positive real cut

**The positive ray.** Write $`w=1`$. For $`r<\rho`$ choose the root in $`U`$, which is real by uniqueness and conjugation. At $`r=\rho`$ the only root in $`V`$ is $`\ell`$. Indeed, Section 5 excludes any other real root. If $`v>0`$, Section 7 gives $`u\le\ell`$ and the bound $`\operatorname{Im}\Phi(\rho,y)\le vD(\rho,u)`$ gives $`D(\rho,u)\ge1`$. Thus $`u\ge\ell-.03`$ and strict increase of $`D`$ on this interval forces $`u=\ell`$. This contradicts $`|y|\le\Phi(\rho,\ell)=\ell`$.

For $`\rho<r\le\rho+.005`$ there is no real root. For $`u\ne\ell`$ use $`\Phi(r,u)\ge\Phi(\rho,u)>u`$, and for $`u=\ell`$ use $`\Phi_r\ge2`$. A root in $`V`$ exists by taking a subsequential limit along $`w\to1`$ from above. Every such root has $`v>0`$ and is interior and simple by Section 7. Two distinct roots would persist above the ray, where uniqueness has already been proved.

For this upper boundary value, $`v=\operatorname{Im}\Phi(r,y)\le vD(r,u)`$, so it is near. By the radial lower bound, convexity at (9) and the real part of the Taylor estimate,

```math
2(r-\rho)\le\Phi(r,u)-u\le 2v^2,\qquad
 .55\le u\le.675,\quad 0<v\le.19. \tag{12}
```

**A closed rectangle.** Let $`\beta=\log(51/50)`$ and write

```math
s=t+\mathrm{i}\theta,\quad -2\le t\le\beta,\quad 0\le\theta\le2\pi,\quad
 z=\rho\mathrm{e}^s,\quad r=\rho\mathrm{e}^t,\quad w=\mathrm{e}^{\mathrm{i}\theta}.
```

Here $`r\le\rho+.005`$. For $`d\ge.5`$ use $`U`$. For $`d\le.5`$ use $`V`$ if $`\theta\le\pi`$ and its conjugate if $`\theta\ge\pi`$, in either case imposing also $`r\ge\rho`$ or $`u\le\ell`$. This last condition selects the inner solution below the critical radius. At $`d=.5`$ the rules agree.

These closed conditions give a unique bounded solution $`Y(s)`$. Its graph is closed, so compactness of the range disk implies continuity by subsequences. Every interior point has a simple root, hence $`Y`$ is holomorphic there. When $`t<0`$ it equals $`L(z)`$. Values at heights $`0`$ and $`2\pi`$ coincide for $`t\le0`$ and are conjugate for $`t>0`$.

**Both differences have the same sign.** Let $`J`$ be $`H-2F`$ or $`3F-H`$ and write $`\widehat J(s)`$ for its value using $`Y(s)`$ in place of $`L(z)`$. We have $`|\widehat J|\le2.75+3(1.965)<12`$. At height zero for $`t>0`$, $`R(r)`$ is real, so $`\operatorname{Im} H=v/r`$. The respective imaginary parts are

```math
v/r-2\mathrm{e}^u\sin v>.1v,\qquad 3\mathrm{e}^u\sin v-v/r>.1v .
```

Indeed $`.99v\le v-v^3/6\le\sin v\le v`$, $`1.73\le\mathrm{e}^u\le1.965`$ and $`.238\le r\le.248`$. Finally (12) gives $`v^2\ge\rho(\mathrm{e}^t-1)\ge.238t`$.
The first inequality has the smaller margin. Dividing by $`v>0`$, the two lower bounds used here are

```math
1/.248-2(1.965)>.102,\qquad
 3(1.73)(.99)-1/.238>.936 .
```

The upper side of the cut in the $`z`$-plane corresponds to the bottom edge of the rectangle. Since the top edge gives the conjugate value, subtracting the top from the bottom doubles each positive imaginary part.

> **Lean modules**  Radial, Selection, Bounds, Shore, Transfer.

## 9. A positive integral controls each coefficient

Keep either choice of $`J`$ from Section 8 and put $`c_k=[z^k]J`$. This coefficient is real by (6). On the logarithmic rectangle define

```math
\Psi(s)=\mathrm{e}^{-ks}\widehat J(s),\qquad
 A(t)=\operatorname{Re}\int_0^{2\pi}\Psi(t+\mathrm{i}\theta)\,\mathrm{d}\theta .
```

**Contour orientation.** Traverse the bottom edge from $`-2`$ to $`\beta`$, the right edge upwards, the top edge from right to left, and the left edge downwards. The imaginary part of the right edge integral is $`A(\beta)`$ because $`\,\mathrm{d} s=\mathrm{i}\,\mathrm{d}\theta`$. The left contributes $`-A(-2)`$. Cauchy's theorem gives

```math
A(-2)= A(\beta)+\int_{-2}^{\beta} g(t)\,\mathrm{d} t,\qquad
 g(t)=\operatorname{Im}\big(\Psi(t)-\Psi(t+2\pi\mathrm{i})\big). \tag{13}
```

Continuity on the closed rectangle and holomorphy inside suffice, by taking a limit of smaller rectangles. This avoids differentiating through the critical boundary point.

The inner edge parametrises $`|z|=\rho\mathrm{e}^{-2}`$, where $`\widehat J(s)=J(z)`$ and $`\mathrm{e}^{-ks}=(\rho/z)^k`$. Cauchy's coefficient formula and the outer bound of Section 8 give

```math
A(-2)=2\pi\rho^k c_k,\qquad |A(\beta)|\le\frac{24\pi}{(51/50)^k}<\frac{96}{(51/50)^k}.
```

**A short interval suffices.** Since $`k`$ is an integer, the exponential weight is identical on the two horizontal edges. Thus $`g=0`$ for $`t\le0`$, and for $`0<t\le\beta`$ we have $`g(t)\ge.2\mathrm{e}^{-kt}v`$ with $`v^2\ge.238t`$. In particular the integrand never contributes negatively.

For $`k\ge1024`$ the interval $`[1/(2k),1/k]`$ lies inside $`(0,\beta]`$ since $`\beta\ge.01`$. There $`(kv)^2\ge.119k>81`$ and $`\mathrm{e}^{-kt}\ge\mathrm{e}^{-1}>1/3`$. Hence

```math
\int_{-2}^{\beta}g(t)\,\mathrm{d} t\ge\frac{1}{2k}\cdot\frac{.6}{k}=\frac{.3}{k^2}.
```

For the error, $`12000 k^2<32(51/50)^k`$ at $`k=1024`$ follows from $`(51/50)^{64}>3.54`$ and $`12000(1024)^2<32(3.54)^{16}`$. The inequality persists since $`(1+1/k)^2<51/50`$. In particular $`96/(51/50)^k<.3/k^2`$. Substitution into (13) gives $`c_k>0`$.

**What is uniform.** Both $`\rho`$ and the equation defining $`L`$ can depend on $`k`$ and $`m`$. In each case the resulting estimate is

```math
2\pi\rho^k c_k\ \ge\ \frac{.3}{k^2}-\frac{96}{(51/50)^k}>0 .
```

Only the sign is needed, so no comparison between the critical radii of different equations enters the proof.

**Closing the induction.** Applying this argument to both choices of $`J`$ and using (6) gives $`2f_k<h_k<3f_k`$. Section 2 used only the upper inequalities in earlier degrees. The finite checks of Section 1 therefore start a strong induction for every $`m\ge3`$. As $`h_k=t_{k+1}`$, the lower range starts at $`n=12`$. The deficit of five at $`(m,n)=(3,11)`$ proves sharpness. ∎

> **Lean modules**  Contour, Extract, Shore, Transfer, Germs, Certify, KimPark42.

## 10. How to verify the finite certificates

**Integer encoding.** The finite calculation checks the recurrences without divisions. For each row $`a`$ write $`\Theta a=(k a_k)_k`$. With $`B=2^{4608}`$ put

```math
P(a)=\sum_{k=0}^{1023}a_k B^k,\qquad
 D_i(a)=\sum_{1\le s\le1023/i}s\,a_s B^{is},\qquad
 D_*(a)=\sum_{i=1}^{1023}D_i(a).
```

Here $`D_i`$ denotes an integer encoding, unrelated to the analytic derivative $`D`$. With $`T_s=h_{s-1}`$ for $`s\ge1`$ and $`h_j`$ denoting the entire row $`(h_{j,k})_k`$ in the next display only, the two tests modulo $`B^{1024}`$ are

```math
P(\Theta f)\equiv D_*(T)P(f),\qquad
 P(\Theta h_j)\equiv\sum_{i=1}^{j}D_i(f)P(h_{j-i}).
```

For the unrestricted table, the second right side becomes $`D_*(f)P(h)`$ with left side $`P(\Theta h)`$. One can compute $`D_*`$ by taking $`i\le31`$ first, then $`i\ge32`$ with $`s\le31`$, since $`32^2>1023`$.

Every table entry is checked to be less than $`2^{2240}`$, and every constant entry equals one. Each right-hand coefficient below degree 1024 is at most $`1023^3\,2^{4480}<B`$ by bounding the number of pairs $`(i,s)`$ and the factor $`s`$. The left-hand digits fit as well. Thus no carry changes a retained digit. Uniqueness of base-$`B`$ digits turns the congruences into (1) and (2). The comparisons in Section 1 are checked on the individual entries.

**Rational estimates.** For $`x=p/q`$ and a box $`i\le J`$, $`s\le N`$, compute the numerator of $`x^{is}`$ as $`p^{is}q^{JN-is}`$ over $`q^{JN}`$. In sums with a factor $`1/i`$ multiply the denominator by $`J!`$ and the numerator of each summand by $`J!/i`$. This reduces the box estimates in Section 2 to integer comparisons.

**Formal proof.** The Lean producer supplies candidate tables. The kernel checks the closed tests by `decide +kernel`, and the proof connects them to the quotient counts. The final declarations `KimPark.conjecture42` and `KimPark.sharpThreshold` use only propositional extensionality, classical choice and quotient soundness. Lean 4.35.0 and Nanoda 0.4.19 accepted the exported proof, with Nanoda checking 51,261 declarations.

**Reproduction.** The accompanying `check.py` builds from source with a prebuilt Mathlib checkout. The script `replay.py` exports both declarations and invokes the two checkers. A separate expansion of the multiset products in `crosscheck.py` agrees with all 14,336 forest and tree entries across the seven tables. The formal proof does not depend on Python output.

**Scope.** OpenAI Codex developed the argument, formalisation and draft. Both checkers examined the same proof. The translation of [1] into definitions and the exposition merit independent review. No claim of priority is made.

**[1]** Eunmi Kim and Seonjeong Park, *Inequalities and asymptotics for locally colored rooted forests and forest-type Fano generalized Bott manifolds*, [arXiv:2612.15972v1](https://arxiv.org/pdf/2612.15972v1#page=16), p. 16, Conjecture 4.2.

> **Lean modules**  Packing, PackedDigits, PackedMultiply, PackedProof, Verify, Producer, Rows, FullRange, Exact, Rational.
