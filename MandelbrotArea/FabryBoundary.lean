module

public import MandelbrotArea.SparseDecay
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Natural boundary for summable series with a discrete lower bound

The argument uses radial contractions and propagation on one disk.
It needs no general gap theorem and no assumption about signs.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Fabry
noncomputable section

variable {ξ z a : ℂ} {s : Finset ℕ} {ε δ r h B M R : ℝ} {n j C : ℕ}
variable {f : ℂ → ℂ} {b : ℕ → ℂ} {L : ℕ} {u : ℝ}

public theorem finite_of_through (w : ‖ξ‖ = 1) (t : Summable (fun j ↦ ‖b j‖))
    (d : Discrete b) (v : Through (series b) ξ) :
    ∀ᶠ n in atTop, b n = 0 := by
  obtain ⟨ε,K,p,_,g⟩ := exponential w t d v
  filter_upwards [g,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*K/ε^2)),eventually_gt_atTop 0] with n l u m
  by_contra e
  have a := mul_le_mul_of_nonneg_right (d n e) (Real.exp_pos (ε*n)).le
  have y := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n)
  have f := Real.pow_div_factorial_le_exp (ε*n) (by positivity) 2
  change 2*K/ε^2 < (n:ℝ) at u
  rw [div_lt_iff₀ (by positivity)] at u
  norm_num [Nat.factorial] at f
  linarith [mul_lt_mul_of_pos_right u (by exact_mod_cast m : (0:ℝ) < n)]

public theorem natural_boundary (t : Summable (fun j ↦ ‖b j‖))
    (d : Discrete b) (u : ∃ᶠ n in atTop, b n ≠ 0) :
    ∀ ξ : ℂ, ‖ξ‖ = 1 → ¬ Through (series b) ξ := by
  intro z w v
  obtain ⟨i,e,l⟩ := (u.and_eventually (finite_of_through w t d v)).exists
  exact e l

end
end MandelbrotArea.Fabry
