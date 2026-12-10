# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Doubly nonnegative cone comparison for semidefinite blocks

## Original statement

    Determine the inclusion relationship in both directions between the NN-type and BD-type generalized doubly nonnegative cones for every product $K$ specified in the assumptions. The authors left this comparison open in the cited preprint.
    
    The Lean target states the full classification. For every such $K$,
    $$
    \begin{aligned}
    \mathrm{DNN}^{\mathrm{NN}}(K) &\subseteq \mathrm{DNN}^{\mathrm{BD}}(K),\\
    \mathrm{DNN}^{\mathrm{BD}}(K) &\subseteq \mathrm{DNN}^{\mathrm{NN}}(K)
    \quad\Longleftrightarrow\quad m_1=\cdots=m_r=1.
    \end{aligned}
    $$
    Thus the forward inclusion is strict exactly when some block has size at least two.

## Source or original work

    Mitsuhiro Nishijima and Kazuhide Nakata posed this comparison in Generalizations of doubly nonnegative cones and their comparison, Section 4.2, page 21, and returned to it in Section 6, page 27, of arXiv:2204.12119v4. These page numbers refer to the preprint. The journal article appeared in 2024 under DOI 10.15807/jorsj.67.84.

## Definitions and assumptions

    Let $p\ge 0$, $r\ge 1$, and $m_1,\ldots,m_r\ge 1$ be integers. For a positive integer $m$, write $\mathbb S^m$ for the real symmetric $m\times m$ matrices and $\mathbb S^m_+$ for their positive semidefinite cone. Let $\operatorname{svec}$ list the upper-triangular entries with off-diagonal entries multiplied by $\sqrt{2}$, so the trace inner product becomes the Euclidean dot product. Write $\operatorname{smat}$ for its inverse. Put
    $$
    n=p+\sum_{h=1}^{r}\frac{m_h(m_h+1)}2,\qquad
    K=\mathbb R_+^p\times\prod_{h=1}^{r}\operatorname{svec}(\mathbb S^{m_h}_+)\subseteq\mathbb R^n.
    $$
    The product Jordan square $q$ squares the orthant coordinates and sends each semidefinite block $z$ to $\operatorname{svec}(\operatorname{smat}(z)^2)$.
    
    Let $\Sigma_{n,4}$ be the cone of finite sums of squares of real homogeneous quadratic polynomials in $n$ variables. Use the trace inner product on $\mathbb S^n$ to take the dual of the zeroth NN approximation,
    $$
    \mathcal K_{\mathrm{NN},0}(K)=
    \{A\in\mathbb S^n:q(x)^{\mathsf T}Aq(x)\in\Sigma_{n,4}\},
    \qquad
    \mathrm{DNN}^{\mathrm{NN}}(K)=\mathcal K_{\mathrm{NN},0}(K)^* .
    $$
    Writing $K^*$ for the Euclidean dual and $\operatorname{Ext}(K^*)$ for the set of nonzero generators of its extreme rays, define
    $$
    \mathrm{DNN}^{\mathrm{BD}}(K)=
    \{X\in\mathbb S^n_+:Xs\in K\ \forall s\in\operatorname{Ext}(K^*)\}.
    $$
    Here $K$ is self-dual, and each of its elements is a finite nonnegative combination of its extreme-ray generators. The Lean target uses the equivalent condition $XK\subseteq K$.
