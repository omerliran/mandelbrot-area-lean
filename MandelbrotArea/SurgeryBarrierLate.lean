module

public import MandelbrotArea.SurgeryBarrierChart
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Excluding every old center at sufficiently large successful times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

open Sublevel

open scoped Classical

public lemma log_limit (p : 0 < t) (q : 0 < K) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      t * (Real.log B + K * Real.log (n+1:ℝ)) < n+1 := by
  have w : 0 < 2*t*K := by positivity
  have z := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [z.eventually (eventually_gt_atTop
    (2*t*Real.log B + 2*t*K*Real.log (2*t*K)))] with n l
  have y : 0 < (n+1:ℝ) := by positivity
  have a := Real.log_le_sub_one_of_pos (div_pos y w)
  rw [Real.log_div y.ne' w.ne'] at a
  have e := mul_le_mul_of_nonneg_right a w.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ w.ne'] at e
  linarith only [l,e,w]

public lemma gap_limit (s : c ∉ attracting) (p : 0 < t) (b : 0 < B) :
    ∀ᶠ n : ℕ in atTop, t * Real.log (B/‖dyn c n‖) < n+1 := by
  filter_upwards [log_limit p Optimal.exponent_pos B] with n u
  have d : NoShort c n := fun i _ g ↦ s (mem_iUnion.mpr ⟨i,g⟩)
  have y := Optimal.bound d
  have z := norm_pos_iff.mpr d.nonzero
  have m : 0 < (n+1:ℝ) := by positivity
  have k := Real.log_le_log one_pos y
  rw [Real.log_one,Real.log_mul (by positivity) z.ne',Real.log_rpow m] at k
  rw [Real.log_div b.ne' z.ne']
  exact (mul_le_mul_of_nonneg_left (by linarith only [k]) p.le).trans_lt u

public theorem old (s : c ∉ attracting) (p : 0 < t) (b : 0 < B) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 * total c n B < t * Real.log (B/‖dyn c n‖) →
      ∀ V ∈ roots c n B, N < period V := by
  have y : 0 < ((N:ℝ)+1) := by positivity
  filter_upwards [gap_limit s (mul_pos y p) b] with n w l V j
  by_contra! k
  have a := (mem_roots.mp j).1
  have h := Nat.div_pos a (period_pos V)
  have z := Nat.mod_lt n (period_pos V)
  have d : n+1 ≤ (N+1) * (2 * (n/period V)) := calc
    n+1 ≤ period V + period V*(n/period V) := by
      have f := Nat.mod_add_div n (period V)
      omega
    _ = period V * (1+n/period V) := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  have g : (n:ℝ)+1 ≤ (N+1) * (2 * ((n/period V:ℕ):ℝ)) := by exact_mod_cast d
  have v := mul_lt_mul_of_pos_left l y
  linarith only [w,g,v,mul_le_mul_of_nonneg_left (single j) y.le]

end Barrier

end
end MandelbrotArea.Periods.Surgery
