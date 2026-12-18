module

public import MandelbrotArea.SurgeryCircuitAway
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
# The derivative controls every tail on a circle in a radial gap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

/-- The multiplier cannot be small at a point separated from every
center with at most n iterates. -/
public lemma uniform (s : c ∉ attracting) (j : i ≤ n)
    (v : ∀ V : ↑components, period V ≤ n →
      dist c (central V).val ≤ 2*dist x (central V).val) :
    min 1 ‖dyn x n‖ ≤ fee n * ‖dyn x i‖ := by
  by_cases h : DeepPoint x i
  · obtain ⟨V,z,b,rfl,t,_⟩ := h.chart
    have u : period V ≤ n := (show period V ≤ i by
      simpa using (Nat.le_div_iff_mul_le (period_pos V)).mp t).trans j
    have y : 1/32 ≤ ‖z‖ := by
      by_contra! d
      have e := disk_increment s V (show ‖z‖ ≤ 1/2 by linarith only [d])
      have k := center_dist_pos s V
      linarith only [v V u,e,mul_lt_mul_of_pos_left d k]
    exact away V (mem_ball_zero_iff.mpr b) y j
  exact (min_le_left _ _).trans ((le_of_not_gt h).trans
    (mul_le_mul_of_nonneg_right (fee_low j) (norm_nonneg _)))

public theorem tail_bound (s : c ∉ attracting) (j : i ≤ n)
    (b : 1 ≤ B) (d : ‖dyn x n‖ ≤ B)
    (v : ∀ V : ↑components, period V ≤ n →
      dist c (central V).val ≤ 2*dist x (central V).val) :
    ‖tail n i x‖ ≤ B * fee n := by
  have e : dyn x i ≠ 0 := by
    intro t
    obtain ⟨V,rfl,l⟩ := center_of_vanishing t
    have y := v V (l.trans j)
    rw [dist_self,mul_zero] at y
    exact (center_dist_pos s V).not_ge y
  have y := uniform s j v
  have p := zero_le_one.trans b
  have k : ‖dyn x n‖ ≤ B * min 1 ‖dyn x n‖ := by
    rw [mul_min_of_nonneg _ _ p,mul_one]
    exact le_min d (le_mul_of_one_le_left (norm_nonneg _) b)
  have u := k.trans (mul_le_mul_of_nonneg_left y p)
  rw [tail_eq j x,norm_mul,← mul_assoc,mul_comm ‖dyn x i‖] at u
  exact le_of_mul_le_mul_right u (norm_pos_iff.mpr e)

public structure Gap (c : ℂ) (n : ℕ) (r : ℝ) : Prop where
  positive : 0 < r
  split : ∀ V : ↑components, period V ≤ n →
    dist c (central V).val ≤ r ∨ 4*r ≤ dist c (central V).val

public lemma Gap.space (g : Gap c n r) (w : x ∈ sphere c (2*r))
    (V : ↑components) (l : period V ≤ n) :
    dist c (central V).val ≤ 2*dist x (central V).val := by
  have k := mem_sphere.mp w
  rcases g.split V l with y|y
  · linarith only [g.positive,k,y,dist_triangle_right x c (central V).val]
  linarith only [k,y,dist_triangle_left c (central V).val x]

end Circuit

end
end MandelbrotArea.Periods.Surgery
