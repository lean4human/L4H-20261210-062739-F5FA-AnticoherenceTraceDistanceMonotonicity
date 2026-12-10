# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Denis–Lacaille–Martin–Serrano-Ensástiga question on trace-distance anticoherence

## Original statement

    Let $N\ge 1$ be an integer, let $1\le t\le N$ be an integer, and let $\rho$ be a density operator on the spin-$N/2$ space $\mathcal H_{N/2}$. Identify this space with the symmetric subspace of $N$ qubits. Write $\rho_S$ for the embedded state and $\rho_t=\operatorname{Tr}_{N-t}(\rho_S)$ for its $t$-qubit reduction, viewed on the symmetric subspace $\mathcal H_{t/2}$. Put $M_t=I_{t+1}/(t+1)$ and define
    $$
    K_t=\max_{\sigma\in\mathcal D(\mathcal H_{t/2})}\|\sigma-M_t\|_1,
    \qquad
    \mathcal A_t^{T,d_1}(\rho)=1-\frac{\|\rho_t-M_t\|_1}{K_t}.
    $$
    Does every $\mathrm{SU}(2)$-covariant quantum channel $\Phi$ on $\mathcal H_{N/2}$ satisfy
    $$
    \mathcal A_t^{T,d_1}(\Phi(\rho))\ge \mathcal A_t^{T,d_1}(\rho)
    $$
    for all such $N$, $t$, and $\rho$?

## Source or original work

    Jérôme Denis, Tara Lacaille, John Martin, and Eduardo Serrano-Ensástiga. “Total, quantum, and classical measures of anticoherence for mixed spin states.” arXiv:2605.29436v1 (2026). Printed and PDF p. 5, §III.A.2, right column, paragraph immediately after Proposition 2 beginning “We also find numerical evidence”. Equations (21)–(24) give the normalized Schatten-distance candidate. Definition 2 and footnote 2 on p. 3 give the channel condition and the mixed-state order range.

## Definitions and assumptions

    The set $\mathcal D(\mathcal H)$ consists of the positive semidefinite trace-one operators on $\mathcal H$. The norm $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}$ is the full Schatten $1$-norm. The channel $\Phi$ is complex-linear, completely positive, and trace-preserving on operators on $\mathcal H_{N/2}$. For each $u\in\mathrm{SU}(2)$, let $U$ be the restriction of $u^{\otimes N}$ to the symmetric subspace. Covariance requires $\Phi(UXU^\dagger)=U\Phi(X)U^\dagger$ for every such $u$ and every operator $X$ on $\mathcal H_{N/2}$.
