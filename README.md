# Erdős Problem 878 — Triple-Logarithmic Upper Bound for `H(x)` (Lean 4)

## 1. Overview

This repository provides a complete, self-contained Lean 4 formalization of Erdős's triple-logarithmic upper bound
$$H(x) = \sum_{1 \le n < x} \frac{f(n)}{n} = O(x \log \log \log x)$$
for the arithmetic function $f(n) = \sum_{p \mid n} p^{\lfloor \log_p n \rfloor}$, formalized as `Erdos878.erdos_878.variants.H_upper_triple_log` in `google-deepmind/formal-conjectures`.

## 2. Target Statement & Upstream Alignment

| Theorem | Upstream File | Upstream Commit | Alignment Status |
| --- | --- | --- | --- |
| `Erdos878.erdos_878.variants.H_upper_triple_log` | [`FormalConjectures/ErdosProblems/878.lean`](https://github.com/google-deepmind/formal-conjectures/blob/53841f2d323f80ce0df7791e2462271084acc89e/FormalConjectures/ErdosProblems/878.lean) | `53841f2d323f80ce0df7791e2462271084acc89e` | **EXACT** |

Target Lean 4 statement (`Challenge.lean` and `Solution.lean`):

```lean
noncomputable def f (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, p ^ Nat.log p n

noncomputable def H (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 x, (f n : ℝ) / n

theorem erdos_878.variants.H_upper_triple_log :
    H =O[atTop] fun x : ℕ ↦
      (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ)))
```

## 3. Mathematical Context & Literature

- **Primary source**: Paul Erdős, *On two unconventional number theoretic functions and on some related problems*, Calcutta Mathematical Society Diamond-Jubilee Commemoration Volume (1908–1968), Part II (1984), pp. 113–121.
- **Problem catalog**: [erdosproblems.com/878](https://www.erdosproblems.com/878).
- **Upstream benchmark**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/53841f2d323f80ce0df7791e2462271084acc89e/FormalConjectures/ErdosProblems/878.lean).

## 4. Proof Architecture

The proof in `Solution.lean` is completely elementary and self-contained (requiring neither the Prime Number Theorem nor analytic contour integration):

1. **Elementary Selberg $\Lambda^2$-Sieve (`primes_in_dyadic_Ioc_le`)**:
   - Proves $\log(z + 1) \le G(z) = \sum_{r \le z,\;\mu^2(r)=1} 1 / \varphi(r)$ by fiberwise decomposition over squarefree radicals.
   - Constructs Selberg weights $\lambda_d$ with $\lambda_1 = 1$, $|\lambda_d| \le 1$, diagonalizes the quadratic main term to $1 / G(z)$, and bounds the error term by $z^2 + z$.
   - Deduces the short-interval prime bound $|\{p \in (M, M + 2^j] : p \text{ prime}\}| \le 10 \cdot 2^j / j$ for all $M \in \mathbb{N}$ and $j \ge 12$.
2. **Summation Interchange & Top-Power Reduction (`prime_contrib_le`, `H_le_main_sum`)**:
   - Interchanges $\sum_{1 \le n < x} \sum_{p \mid n}$ and reindexes $n = m p$ by $j = \lfloor \log_p m \rfloor$.
   - Lower blocks $j < K - 1$ (where $K = \lfloor \log_p x \rfloor$) sum to at most $2 x (1 + \log p) / p^2$, whose sum over all primes converges ($\le 32 x$ via dyadic grouping).
   - The top block $j = K - 1$ contributes at most $1 + \frac{x}{p} e^{-r_p} r_p$, where $r_p = \log x - K \log p \ge 0$, yielding $H(x) \le 33 x + x \sum_{p < x} e^{-r_p} r_p / p$.
3. **Splitting $\sum_{p < x} e^{-r_p} r_p / p = O(\log\log\log x)$**:
   - **Small primes** ($p \le Y := \lfloor (\log x)^3 \rfloor$): $e^{-r_p} r_p \le 1$, and dyadic blocks $(2^j, 2^{j+1}]$ with `primes_in_dyadic_Ioc_le` give $\sum_{p \le Y} 1/p \le 4096 + 10(1 + \log \lfloor \log_2 Y \rfloor) = O(\log\log\log x)$.
   - **Large primes** ($Y < p < x$): grouped by $K = \lfloor \log_p x \rfloor \in [1, \lfloor \log x \rfloor]$ with $t = x^{1/K}$:
     - *Far from root* ($p \le t / 2$): for $K = 1$, $\sum_{p < x} \log(x/p)/x \le 1$ from $x^x / x! \le e^x$; for $K \ge 2$, $e^{-r_p} r_p \le 2 e^{-r_p/2}$ gives $\le 2 (3/4)^K$, summing to $O(1)$.
     - *Near root* ($t/2 < p \le t$): covered by dyadic blocks of length $L = 2^j \asymp t / (4 K)$ (with $j \ge \log\log x \ge 12$) from $\lfloor t \rfloor$ downward; block $m$ has $r_p \ge m/8$, $1/p \le 2/t$, and at most $10 L / j$ primes, giving $\le 170 / (K \log\log x)$ per $K$ and $\le 340 = O(1)$ overall.

## 5. Repository Structure

- `Challenge.lean` — Exact upstream statement (`f`, `H`, `erdos_878.variants.H_upper_triple_log`) with `sorry` placeholder for comparator verification.
- `Solution.lean` — Complete, zero-`sorry`, zero-warning Lean 4 proof.
- `comparator.json` — Palomar comparator configuration (`theorem_names`, `definition_names: []`, `permitted_axioms`).
- `formalization.yaml` — Palomar Registry metadata (`v0.4`).
- `.github/workflows/palomar-preflight.yml` — Pinned official Palomar Preflight verification workflow.
- `lakefile.toml` / `lean-toolchain` — Reproducible Lean 4.36.0 + Mathlib build configuration.

## 6. Toolchain & Dependencies

- **Lean**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **External axioms**: Standard Lean core axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## 7. Build & Verification Instructions

```bash
lake build Challenge Solution
```

To check axioms directly:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms Erdos878.erdos_878.variants.H_upper_triple_log
EOF
```

## 8. Verification Status

- `lake build Challenge Solution`: **PASS** (0 errors, 0 warnings in `Solution.lean`).
- `#print axioms Erdos878.erdos_878.variants.H_upper_triple_log`: depends only on `[propext, Classical.choice, Quot.sound]`.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- Mechanical pre-publish verification (`verify_before_publish.py`): **15/15 PASS** (including standalone `lean -o` re-compilation, two-way `pp.all` alignment, and upstream alignment).

## 9. Related Formalizations

- [`dumbjack/erdos-878-liminf-lean`](https://github.com/dumbjack/erdos-878-liminf-lean) — `Erdos878.erdos_878.variants.H_div_self_liminf_finite`
- [`dumbjack/erdos-878-limsup-lean`](https://github.com/dumbjack/erdos-878-limsup-lean) — `Erdos878.erdos_878.variants.H_div_self_limsup_infinite`
- [`dumbjack/erdos-878-quadruple-log-lean`](https://github.com/dumbjack/erdos-878-quadruple-log-lean) — `Erdos878.erdos_878.variants.H_lower_quadruple_log_infinitely_often`
- [`dumbjack/erdos-950-weaker-pi-lean`](https://github.com/dumbjack/erdos-950-weaker-pi-lean) — Shares the elementary Selberg $\Lambda^2$-sieve short-interval prime bound.

## 10. Authorship & AI Assistance Disclosure

- **Author & Maintainer**: 洪浩淼 (Hong Haomiao) / `dumbjack`
- **AI Assistance**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. License

Licensed under the [Apache License, Version 2.0](LICENSE).
