# Log-Periodic Continuum Limit and Macroscopic Oscillation in the Cyclic Random-Target Duel (MathOverflow 363032, OEIS A071818, OEIS A336233)

Unconditional Lean 4 resolution of the $p = 1$ asymptotic dynamics of
[MathOverflow question 363032](https://mathoverflow.net/questions/363032) (*"What is the asymptotic
dynamics of the winning position in this game?"*, posed by Eric on June 14, 2020 and revised on
June 18, 2020), settling the uniform asymptotic scaling law of
[OEIS A071818](https://oeis.org/A071818) (Henry Bottomley, June 7, 2002) and the macroscopic
oscillation and non-convergence of [OEIS A336233](https://oeis.org/A336233) (Yancheng Lu, July 13,
2020, *"Random Josephus Game"*), together with a standalone AMS LaTeX paper.

## Main Results

In the $n$-player cyclic random-target mock duel with marksmanship $p \in (0, 1]$, players
$1, 2, \dots, n$ take turns cyclically starting from player $1$; on each turn the active shooter
selects one of the other remaining players uniformly at random and eliminates that target with
probability $p$, continuing until one survivor wins. Let $s(p, n, k)$ (`s p n k`) be player $k$'s
absorption winning probability in the finite Markov chain (`step p n`), and call
$b \in \{1, \dots, n\}$ a best position (`IsBest p n b`) if $s(p, n, k) \le s(p, n, b)$ for all
$1 \le k \le n$.

1. **`Mathoverflow363032.s_rec_general`** (together with `s_nonneg`, `sum_s_eq_one`, `s_rec_first`,
   and `s_rec_second`): Normalization $\sum_{k=1}^n s(p, n, k) = 1$ and the exact three-branch
   cyclic recurrence for all $p \in (0, 1]$ and $n \ge 2$, derived directly from the finite
   absorbing Markov chain.
2. **`Mathoverflow363032.uniform_log_periodic_profile`**: At $p = 1$, there exist a Lipschitz
   continuous, $1$-periodic, nonnegative, unit-mean profile $\Psi : \mathbb{R} \to \mathbb{R}$ and
   $L > 0$ with certified fundamental Fourier mode
   $\bigl|\int_0^1 \Psi(z) e^{2\pi i z}\,dz\bigr| \ge \frac{1}{50}$ such that
   $$\max_{1 \le k \le n} \Bigl|n \cdot s(1, n, k) - \Psi\Bigl(\ln n - \frac{k - 1}{n}\Bigr)\Bigr| \longrightarrow 0 \qquad (n \to \infty),$$
   yielding the uniform asymptotic formula
   $T(n, k) = (n - 1)!\,n^{-1}\bigl(\Psi(\ln n - (k - 1)/n) + o(1)\bigr)$ for OEIS A071818.
3. **`Mathoverflow363032.best_scaled_prob_tendsto`**,
   **`Mathoverflow363032.liminf_lt_limsup_best_ratio_one`**, and
   **`Mathoverflow363032.not_tendsto_best_ratio_one`**: For every maximizer sequence $B(n)$ at
   $p = 1$ (including OEIS A336233), $n \cdot s(1, n, B(n)) \to M_* = \sup \Psi > 1$,
   $\liminf_{n \to \infty} B(n) / n < \limsup_{n \to \infty} B(n) / n$, and $B(n) / n$ fails to
   converge (refuting $\lim_{n \to \infty} B(n) / n = 0$).
4. **`Mathoverflow363032.mathoverflow_363032`**: Disproves the universal convergence statement for
   $B(n) / n$ across $p \in (0, 1]$ (and hence its conjunction with the small-$p$ statement). The
   small-$p$ questions — whether $\lim_{n \to \infty} B(n) / n$ exists for some $p \in (0, 1)$ and
   whether $\lim_{n \to \infty} B(n) = 1$ for sufficiently small $p > 0$ — remain open.

All theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`,
zero custom axioms, zero `decide` tactic or `native_decide`, zero `maxHeartbeats` overrides) and
only seven fine-grained Mathlib imports.

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (92 lines).
- `Solution.lean` — re-exports `Mathoverflow363032` for mechanical verification by `lake comparator`.
- `Mathoverflow363032.lean` — complete self-contained Lean 4 formalization (4,982 lines).
- `paper/mathoverflow_363032.tex`, `paper/mathoverflow_363032.pdf` — standalone 11-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification (6 exported theorems).
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
