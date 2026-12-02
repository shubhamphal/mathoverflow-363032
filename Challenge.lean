module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Mathoverflow363032

open Filter Topology

/-- A state of the `n`-player game: remaining players and current shooter. -/
public abbrev State (n : ℕ) := Finset (Fin n) × Fin n

/-- The next remaining player after `i` in the cyclic order on `Fin n`. -/
@[expose] public def nextShooter {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : Fin n :=
  if h : (A.filter fun j ↦ i < j).Nonempty then (A.filter fun j ↦ i < j).min' h
  else if h' : A.Nonempty then A.min' h' else i

/-- One-turn transition matrix of the `n`-player cyclic random-target duel. -/
@[expose] public noncomputable def step (p : ℝ) (n : ℕ) : Matrix (State n) (State n) ℝ := fun x y ↦
  if x.1.card ≤ 1 ∨ x.2 ∉ x.1 then (if y = x then 1 else 0)
  else
    (1 - p) * (if y = (x.1, nextShooter x.1 x.2) then 1 else 0) +
      ∑ t ∈ x.1.erase x.2,
        p / ((x.1.card : ℝ) - 1) *
          (if y = (x.1.erase t, nextShooter (x.1.erase t) x.2) then 1 else 0)

/-- Absorption winning probability of player `k : Fin n` in the `n`-player game. -/
@[expose] public noncomputable def winProb (p : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  ⨆ t : ℕ, ∑ j : Fin n, (step p n ^ t) (Finset.univ, ⟨0, Fin.pos k⟩) ({k}, j)

/-- Winning probability `s(p, n, k)` of player `k ∈ {1, ..., n}` in the `n`-player game. -/
@[expose] public noncomputable def s (p : ℝ) (n k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then winProb p n ⟨k - 1, (Nat.sub_lt h.1 Nat.one_pos).trans_le h.2⟩ else 0

/-- Player `b ∈ {1, ..., n}` achieves the maximum winning probability in the `n`-player game. -/
@[expose] public def IsBest (p : ℝ) (n b : ℕ) : Prop :=
  1 ≤ b ∧ b ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → s p n k ≤ s p n b

/-- General branch (`3 ≤ k ≤ n`) of the cyclic random-target duel recurrence. -/
public theorem s_rec_general {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n k : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    s p n k = (1 - p) * s p n (k - 1) +
      ((n : ℝ) - k) / ((n : ℝ) - 1) * p * s p (n - 1) (k - 1) +
      ((k : ℝ) - 2) / ((n : ℝ) - 1) * p * s p (n - 1) (k - 2) := by
  sorry

/-- Exact uniform log-periodic continuum limit at `p = 1`. -/
public theorem uniform_log_periodic_profile :
    ∃ (Ψ : ℝ → ℝ) (L : ℝ),
      0 < L ∧
      (∀ x y : ℝ, |Ψ x - Ψ y| ≤ L * |x - y|) ∧
      Continuous Ψ ∧
      Function.Periodic Ψ 1 ∧
      (∀ z : ℝ, 0 ≤ Ψ z) ∧
      (∫ z in (0 : ℝ)..1, Ψ z) = 1 ∧
      (1 : ℝ) / 50 ≤
        ‖∫ z in (0 : ℝ)..1, (Ψ z : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))‖ ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ k, 1 ≤ k → k ≤ n →
        |(n : ℝ) * s 1 n k - Ψ (Real.log (n : ℝ) - ((k - 1 : ℕ) : ℝ) / (n : ℝ))| < ε) := by
  sorry

/-- Convergence of the maximum scaled winning probability `n * s(1, n, B(n)) → M_* > 1`. -/
public theorem best_scaled_prob_tendsto :
    ∃ Mstar : ℝ, 1 < Mstar ∧
      ∀ B : ℕ → ℕ, (∀ n, 1 ≤ n → IsBest 1 n (B n)) →
        Tendsto (fun n : ℕ ↦ (n : ℝ) * s 1 n (B n)) atTop (𝓝 Mstar) := by
  sorry

/-- Persistent macroscopic oscillation `liminf (B(n) / n) < limsup (B(n) / n)` at `p = 1`. -/
public theorem liminf_lt_limsup_best_ratio_one (B : ℕ → ℕ)
    (hB : ∀ n, 1 ≤ n → IsBest 1 n (B n)) :
    Filter.liminf (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ)) atTop <
      Filter.limsup (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ)) atTop := by
  sorry

/-- Divergence of `B(n) / n` at `p = 1` for every maximizer sequence `B(n)`. -/
public theorem not_tendsto_best_ratio_one (B : ℕ → ℕ)
    (hB : ∀ n, 1 ≤ n → IsBest 1 n (B n)) :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ)) atTop (𝓝 L) := by
  sorry

/-- Negative resolution of the universal convergence question of MathOverflow 363032. -/
public theorem mathoverflow_363032 :
    ¬ ((∀ p : ℝ, 0 < p → p ≤ 1 → ∀ B : ℕ → ℕ, (∀ n, 1 ≤ n → IsBest p n (B n)) →
          ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (B n : ℝ) / n) atTop (𝓝 L)) ∧
        ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ B : ℕ → ℕ,
          (∀ n, 1 ≤ n → IsBest p n (B n)) → Tendsto (fun n : ℕ ↦ (B n : ℝ)) atTop (𝓝 1)) := by
  sorry

end Mathoverflow363032
