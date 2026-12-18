module

public import MandelbrotArea.SurgeryInducedReturn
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
# Remainder block counts at earlier superattracting parameters
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

open Visits
variable {q N : ℕ} {K T W D : Set ℂ} {η : ℝ}

namespace Earlier
variable (h₀ : Earlier q U S n ε C B V)
include h₀

public lemma lower (p : 0 < r) (a : ball 0 r ⊆ S) (w : ε ≤ r/4) :
    1 ≤ 8*((((n%period V)/q:ℕ):ℝ)+1)^Optimal.exponent *
      ‖dyn (central V).val (n%period V)‖ := by
  obtain ⟨_,_,d⟩ := h₀.retained
  have u := Nat.div_mul_cancel h₀.residue
  have y := Nat.mod_lt n (period_pos V)
  have s := (before V (Dirichlet.center_in V)).weaken
    (show ((n%period V)/q)*q ≤ period V - 1 by omega)
  have t := Induced.returns d s p a (by rw [u];exact h₀.value.le.trans w)
  rwa [u] at t

public theorem cost (p : 0 < r) (a : ball 0 r ⊆ S) (w : ε ≤ r/4) (u : 0 ≤ C) :
    C^(n/period V) ≤ 8*((((n%period V)/q:ℕ):ℝ)+1)^Optimal.exponent * B := by
  have j := mul_le_mul_of_nonneg_left (h₀.lower p a w) (pow_nonneg u (n/period V))
  have k := mul_le_mul_of_nonneg_left h₀.derivative
    (show 0 ≤ 8*((((n%period V)/q:ℕ):ℝ)+1)^Optimal.exponent by positivity)
  linarith only [j,k]

public theorem blocks (p : 0 < r) (a : ball 0 r ⊆ S) (w : ε ≤ r/4)
    (u : 1 ≤ C) (b : 0 ≤ B) (l : 8*((N:ℝ)+1)^Optimal.exponent * B < C) :
    N < (n%period V)/q := by
  by_contra! y
  have k : ((((n%period V)/q:ℕ):ℝ)+1) ≤ N+1 := by exact_mod_cast Nat.add_le_add_right y 1
  have t := Nat.div_pos h₀.period_le (period_pos V)
  apply l.not_ge
  calc
    C ≤ C^(n/period V) := by simpa using pow_le_pow_right₀ u t
    _ ≤ _ := h₀.cost p a w (zero_le_one.trans u)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) k Optimal.exponent_pos.le) (by norm_num)) b

end Earlier
end Terminal

end
end MandelbrotArea.Periods.Surgery
