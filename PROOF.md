# Extremal Uniform (ℓ₁, ℓ₂)-Intersecting Families Have ℓ₁ = ℓ₂ Unless n = 5

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/marmor-path-intersecting-families>
- **Source problem:** arXiv:2210.11858
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24878120>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Marmor proved that a $k$-uniform family $(A_1,\dots,A_m)$ of distinct subsets of an $n$-element set in which consecutive members meet in $\ell_1$ points and all other pairs meet in $\ell_2$ points has $m \le n$. Extremal families with $\ell_1 = \ell_2$ are exactly the symmetric designs, and on $5$ points there is a sporadic extremal family with $(k,\ell_1,\ell_2) = (2,0,1)$. Marmor asked (Question~5.1) whether an extremal family with $\ell_1 \ne \ell_2$ exists for some $n \ne 5$. We show that none does: for every $n \ge 3$ with $n \ne 5$, every extremal family has $\ell_1 = \ell_2$. The proof uses the first two moments of the point-incidence sums $f_w(x) = \sum_{i : x \in A_i} w_i$. Put $a = k - \ell_2$ and $d = \ell_1 - \ell_2$. When $2|d| > a$, integrality of $f_w$ on three explicit test vectors forces $n = 5$. When $2|d| \le a$, the tridiagonal path form is positive definite, and two Cauchy--Schwarz estimates trap the integer $k^2 - n\ell_2$ strictly between two consecutive integers.

## Introduction

Bose's uniform form~\cite{Bos49} of Fisher's inequality~\cite{Fis40} says that $m$ distinct $k$-subsets of an $n$-set with all pairwise intersections of one size satisfy $m \le n$. Marmor~\cite{Mar25} extended this to a path-shaped intersection pattern: an ordered family $(A_1,\dots,A_m)$ is *$k$-uniform* if $|A_i| = k$ for all $i$, and *$(\ell_1,\ell_2)$-intersecting* if $|A_i \cap A_j| = \ell_1$ whenever $|i-j| = 1$ and $|A_i \cap A_j| = \ell_2$ whenever $|i-j| \ge 2$ \cite[Definition~1.5]{Mar25}. He proved that every $k$-uniform $(\ell_1,\ell_2)$-intersecting family of $m$ distinct subsets of $[n]$ satisfies $m \le n$ \cite[Theorem~1.7]{Mar25}, and applied this to symmetric pattern-avoiding sets.

In \cite[Section~5.1]{Mar25} Marmor turned to the *extremal* families, those with $m = n$. When $\ell_1 = \ell_2$ these are precisely the symmetric designs. Besides these, he found exactly one example up to permuting points and complementing sets,
\[
  \mathcal{F}_5 = \bigl(\{1,2\},\ \{3,4\},\ \{1,5\},\ \{2,3\},\ \{1,4\}\bigr), \qquad (n,k,\ell_1,\ell_2) = (5,2,0,1),
\]
which describes the descent distribution of any Knuth class of standard Young tableaux of shape $(2,2,2)$. In Question~5.1 he asked: *Is there a uniform $(\ell_1,\ell_2)$-intersecting family with $\ell_1 \ne \ell_2$ and $n \ne 5$?* A computer search for all $n \le 16$ found none. Here ``family'' means an extremal family, as the context makes clear; without $m = n$ the question is trivial, since $(\{1,2\},\{3,4\},\{1,5\})$ is $2$-uniform and $(0,1)$-intersecting on $[n]$ for every $n \ge 5$. We answer it in the negative.

**Theorem.** 
Let $n \ge 3$ with $n \ne 5$, let $X$ be an $n$-element set, and let $k,\ell_1,\ell_2 \ge 0$ be integers. If $(A_1,\dots,A_n)$ is a family of $n$ pairwise distinct $k$-subsets of $X$ such that $|A_i \cap A_j| = \ell_1$ whenever $|i-j| = 1$ and $|A_i \cap A_j| = \ell_2$ whenever $|i-j| \ge 2$, then $\ell_1 = \ell_2$.

The guard $n \ge 3$ is needed for both kinds of index pairs to occur: for $n \le 2$ no pair has $|i-j| \ge 2$, so $\ell_2$ is unconstrained.

The idea comes from the symmetric-design identity $k(k-1) = \lambda(n-1)$, equivalently $k^2 - n\lambda = k - \lambda$. For an $(\ell_1,\ell_2)$-intersecting family the Gram matrix of the incidence vectors is $\ell_2 J$ plus the tridiagonal path matrix $aI + d\,\mathrm{Adj}(P_n)$, where $a = k - \ell_2$ and $d = \ell_1 - \ell_2$. Its two end rows break the regularity behind that identity. We show that the resulting correction to the integer $N = k^2 - n\ell_2$ is nonzero and smaller than $1$ in absolute value in the range $2|d| \le a$, where the path part is positive definite (Proposition~(prop:pd)). In the remaining range $2|d| > a$ the path part may be indefinite, and integrality of the point-incidence sums alone pins the parameters down to those of $\mathcal{F}_5$ (Proposition~(prop:indef)). Both steps use only the two moment identities~(eq:moments) below.

## Moments and a discrete hypermetric bound

Fix a family as in Theorem~(thm:main), assume $\ell_1 \ne \ell_2$, and put
\[
  a \coloneqq k - \ell_2, \qquad d \coloneqq \ell_1 - \ell_2 \in \Z \setminus \{0\}.
\]
Since $n \ge 3$, the sets $A_1 \ne A_3$ satisfy $|A_1 \cap A_3| = \ell_2$. Both have size $k$, so $\ell_2 \le k - 1$, that is, $a \ge 1$. Moreover $n \ge |A_1 \cup A_3| = 2k - \ell_2 = 2a + \ell_2$, so
\begin{equation}
  a \ge 1 \qquad\text{and}\qquad 2a \le n.
\end{equation}
All intersection sizes are captured by
\[
  |A_i \cap A_j| = \ell_2 + a\,\delta_{ij} + d\,[\,|i-j| = 1\,] \qquad (1 \le i,j \le n).
\]

For a weight vector $w = (w_1,\dots,w_n) \in \Q^n$ let $S(w) = \sum_i w_i$, define the *point-incidence sum* $f_w \colon X \to \Q$ by $f_w(x) = \sum_{i : x \in A_i} w_i$, and let
\[
  q(w) \coloneqq a \sum_{i=1}^{n} w_i^2 + 2d \sum_{i=1}^{n-1} w_i w_{i+1}
\]
be the quadratic form of the path matrix. Double counting gives $\sum_x f_w(x) = \sum_i |A_i|\,w_i$ and $\sum_x f_w(x)^2 = \sum_{i,j} |A_i \cap A_j|\, w_i w_j$, and therefore
\begin{equation}
  \sum_{x \in X} f_w(x) = k\,S(w), \qquad \sum_{x \in X} f_w(x)^2 = q(w) + \ell_2\, S(w)^2.
\end{equation}

The first consequence uses only that $f_w$ is integer-valued on integer weights.

**Lemma.** 
Let $c \in \Z$ and let $w \in \Z^n$ satisfy $S(w) = 2c+1$. Then
\begin{equation}
  q(w) + c(c+1)\,n \ \ge\ (2c+1)^2 a.
\end{equation}

**Proof.** 
Each value $f_w(x)$ is an integer, so it does not lie strictly between $c$ and $c+1$, and $(f_w(x) - c)(f_w(x) - c - 1) \ge 0$. Summing over the $n$ points of $X$ and inserting~(eq:moments) with $k = a + \ell_2$ and $S(w) = 2c+1$ gives
\[
  0 \le q(w) + \ell_2(2c+1)^2 - (2c+1)(a+\ell_2)(2c+1) + c(c+1)\,n = q(w) - (2c+1)^2 a + c(c+1)\,n. \qedhere
\]

For $c = 0$, inequality~(eq:hyper) is the hypermetric inequality $\sum_{i,j} w_i w_j\, |A_i \,\triangle\, A_j| \le 0$ for integer vectors with $S(w) = 1$, applied to the symmetric-difference metric. For metrics of this kind it goes back to Deza~\cite{Dez60} and Kelly~\cite{Kel70}. We need only the elementary form above.

## The range \texorpdfstring{$2|d| > a$
{2|d| > a}}

Lemma~(lem:hyper) bounds $q$ from below on integer vectors with odd sum. If $|d|$ is large compared with $a$, then $q$ is very negative on vectors that alternate in sign (when $d > 0$) or have long runs of one sign (when $d < 0$). One alternating vector rules out $d > 0$. For $d < 0$ the vector must still have sum $1$, so we take a block of $+1$'s and a block of $-1$'s separated by a single zero, which avoids paying for an adjacency of opposite signs.

**Proposition.** 
If $2|d| > a$, then $a = 1$, $d = -1$ and $n = 5$.

**Proof.** 
Apply~(eq:hyper) with $c = 0$ to $w = (1,-1,1,0,\dots,0)$, which is possible since $n \ge 3$. Here $\sum w_i^2 = 3$ and $\sum w_i w_{i+1} = -2$, so $3a - 4d \ge a$, that is, $2d \le a$. Together with $2|d| > a$ this forces $d = -e$ with $e \ge 1$ and
\begin{equation}
  2e \ge a + 1.
\end{equation}
Next apply~(eq:hyper) with $c = 1$ to $w = (1,1,1,0,\dots,0)$, for which $q(w) = 3a - 4e$. This gives $3a - 4e + 2n \ge 9a$, so
\begin{equation}
  n \ge 3a + 2e.
\end{equation}
For an integer $r \ge 1$ with $2r + 2 \le n$, let $w^{(r)}$ consist of $r+1$ entries $1$, then one $0$, then $r$ entries $-1$, then zeros. It has $S(w^{(r)}) = 1$, $\sum (w^{(r)}_i)^2 = 2r+1$ and $\sum w^{(r)}_i w^{(r)}_{i+1} = r + (r-1)$. Inequality~(eq:hyper) with $c = 0$ gives $(2r+1)a - 2(2r-1)e \ge a$, that is,
\begin{equation}
  r a \ge (2r - 1)\,e \qquad (1 \le r,\ 2r+2 \le n).
\end{equation}
By~(eq:n), $n - (2a+2) \ge a + 2e - 2 \ge 1$, so we may take $r = a$ in~(eq:block), getting $a^2 \ge (2a-1)e$. Doubling and using~(eq:e),
\[
  2a^2 \ge (2a-1)(2e) \ge (2a-1)(a+1) = 2a^2 + a - 1,
\]
so $a = 1$, and then $1 \ge e$, so $e = 1$. Now~(eq:n) gives $n \ge 5$. If $n \ge 6$, then $r = 2$ is admissible in~(eq:block) and yields $2 \ge 3$, which is absurd. Hence $n = 5$.

The parameters $a = 1$ and $d = -1$ are those of $\mathcal{F}_5$, where $k = 2$, $\ell_1 = 0$ and $\ell_2 = 1$. So the sporadic family sits exactly at the point where this argument stops.

## The positive-definite range \texorpdfstring{$2|d| \le a$
{2|d| <= a}}

When $2|d| \le a$, the form $q$ is positive definite, so the map $w \mapsto f_w$ is invertible. We compare two Cauchy--Schwarz estimates for $N = k^2 - n\ell_2$: one at the all-ones vector $\one$, and one at the dual vector $w^*$ with $f_{w^*} \equiv 1$. For $d = 0$ both give exactly $N = a$, which is the symmetric-design identity. For $d \ne 0$ the two end rows of the path shift both the upper and the lower bound to the same side of $\theta = a + 2d$, by less than $1$. This confines the integer $N$ to $(\theta - 1, \theta)$ when $d > 0$ and to $(\theta, \theta + 1)$ when $d < 0$, and neither interval contains an integer.

Write $\varepsilon = \operatorname{sgn}(d) \in \{\pm 1\}$. Expanding the squares, for every $w \in \Q^n$,
\begin{equation}
  q(w) = (a - 2|d|) \sum_{i=1}^{n} w_i^2 + |d|\Bigl(w_1^2 + \sum_{i=1}^{n-1} (w_i + \varepsilon w_{i+1})^2 + w_n^2\Bigr).
\end{equation}
If $2|d| \le a$, both terms are nonnegative. The bracket vanishes only if $w_1 = 0$ and $w_{i+1} = -\varepsilon w_i$ for all $i$, that is, only if $w = 0$. So the bracket and $q$ are positive for all $w \ne 0$.

**Proposition.** 
The case $2|d| \le a$ does not occur.

**Proof.** 
Put $\theta = a + 2d$ and $N = k^2 - n\ell_2$, both integers. For any $w \in \Q^n$, Cauchy--Schwarz over the $n$ points of $X$ and~(eq:moments) give $k^2 S(w)^2 \le n\bigl(q(w) + \ell_2 S(w)^2\bigr)$, that is,
\begin{equation}
  N\,S(w)^2 \le n\,q(w).
\end{equation}
At $w = \one$ we have $S(\one) = n$ and $q(\one) = na + 2(n-1)d = n\theta - 2d$, so
\begin{equation}
  N \le \theta - \frac{2d}{n}.
\end{equation}
The linear map $w \mapsto f_w$ from $\Q^n$ to $\Q^X$ is injective: if $f_w = 0$, then~(eq:moments) gives $0 = q(w) + \ell_2 S(w)^2 \ge q(w)$, so $w = 0$. Since $|X| = n$, the map is also surjective, and there is $w^* \in \Q^n$ with $f_{w^*} \equiv 1$. By~(eq:moments), $k\,S(w^*) = n$ and $n = q(w^*) + \ell_2 S(w^*)^2$. Hence $S(w^*) = n/k > 0$ and
\begin{equation}
  N = \frac{n\,q(w^*)}{S(w^*)^2}.
\end{equation}
We bound $q(w^*)$ from below using~(eq:sos) and write $S = S(w^*)$. In both cases we use $\sum_i (w^*_i)^2 \ge S^2/n$, which follows from Cauchy--Schwarz.

If $d > 0$, then $\varepsilon = 1$. The $n+1$ numbers $w^*_1,\ w^*_1 + w^*_2,\ \dots,\ w^*_{n-1} + w^*_n,\ w^*_n$ sum to $2S$, so by Cauchy--Schwarz the bracket in~(eq:sos) is at least $4S^2/(n+1)$. Then~(eq:dual) gives
\[
  N \ge (a - 2d) + \frac{4dn}{n+1} = \theta - \frac{4d}{n+1}.
\]
By~(eq:params), $1 \le 4d \le 2a \le n < n+1$. With~(eq:upper) this gives $N \in [\theta - \frac{4d}{n+1}, \theta - \frac{2d}{n}] \subset (\theta - 1, \theta)$, which is impossible for an integer $N$.

If $d < 0$, then $\theta = a - 2|d| \ge 0$, and the bracket in~(eq:sos) is positive because $w^* \ne 0$. Hence $q(w^*) > \theta S^2/n$, and~(eq:dual) gives $N > \theta$. By~(eq:params), $1 \le 2|d| \le a \le n/2 < n$. With~(eq:upper) this gives $\theta < N \le \theta + 2|d|/n < \theta + 1$, again impossible.

**Proof (Proof of Theorem~(thm:main)).** 
If $\ell_1 \ne \ell_2$, then either $2|d| > a$, which forces $n = 5$ by Proposition~(prop:indef), or $2|d| \le a$, which is impossible by Proposition~(prop:pd). Since $n \ne 5$, we conclude that $\ell_1 = \ell_2$.

The argument treats all $n$ uniformly and does not rely on any computer search for small $n$.

## Verification and Acknowledgments

The language models Gemini 4 Neon and Claude Opus 5.5 did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.24878121>.

## References

- **[Bos49]** R.~C. Bose, *A note on {F*isher's inequality for balanced incomplete block designs}, Ann. Math. Statistics **20** (1949), 619--620, [doi:10.1214/aoms/1177729958](https://doi.org/10.1214/aoms/1177729958).

- **[Dez60]** M.~E. Tylkin (M. Deza), *On {H*amming geometry of unitary cubes}, Dokl. Akad. Nauk SSSR **134** (1960), no.~5, 1037--1040 (Russian).

- **[Fis40]** R.~A. Fisher, *An examination of the different possible solutions of a problem in incomplete blocks*, Ann. Eugenics **10** (1940), 52--75, [doi:10.1111/j.1469-1809.1940.tb02237.x](https://doi.org/10.1111/j.1469-1809.1940.tb02237.x).

- **[Kel70]** J.~B. Kelly, *Metric inequalities and symmetric differences*, Inequalities, {II} ({P}roc. {S}econd {S}ympos., {U}.{S}. {A}ir {F}orce {A}cad., 1967), Academic Press, New York, 1970, pp.~193--212.

- **[Mar25]** A.~Marmor, *Tight lower bound for pattern avoidance and symmetric functions*, Israel J. Math. **270** (2025), 337--356, [doi:10.1007/s11856-025-2783-5](https://doi.org/10.1007/s11856-025-2783-5); [arXiv:2210.11858](https://arxiv.org/abs/2210.11858).
