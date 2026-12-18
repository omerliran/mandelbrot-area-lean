module

public import MandelbrotArea.RescaleRoot
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Comparison of the derivative along the central preimage with the critical derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Ramified Landing FullPull

public lemma derivative_start (c z : ℂ) (q : ℕ) :
    ‖mulAt c z (q+1)‖ = 2 * ‖z‖ * ‖deriv ((quad c)^[q]) (quad c z)‖ := by
  have e := (state c (quad c z) q).2.comp z (quad_deriv c z)
  rw [← (show deriv ((quad c)^[q+1]) z = mulAt c z (q+1) from (state c z (q+1)).2.deriv),
    iterate_succ,e.deriv,(state c (quad c z) q).2.deriv,norm_mul,norm_mul,
    Complex.norm_ofNat,mul_comm]

public lemma critical_step (c : ℂ) (q : ℕ) :
    ‖dyn c (q+1)‖ = 2 * ‖critical q c‖ * ‖dyn c q‖ := by
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_ofNat]

namespace Branch
variable (h : Branch c n q B d)
include h

public lemma compare (a : (quad c)^[q+1] z = 0) (t : B*‖z‖^2 < d) :
    ‖mulAt c z (q+1)‖^2 ≤ 32*‖dyn c (q+1)‖ ∧
    ‖dyn c (q+1)‖ ≤ 2*‖mulAt c z (q+1)‖^2 := by
  have x : dist (quad c z) c = ‖z‖^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have v : 8*‖z‖^2 < B*d/2 := by
    linarith only [t,h.positive,mul_le_mul_of_nonneg_right h.large (sq_nonneg ‖z‖),
      mul_le_mul_of_nonneg_right h.large h.positive.le]
  have u : ball (quad c z) (B*d/2) ⊆ ball c (B*d) := by
    intro y m
    exact mem_ball.mpr ((dist_triangle y _ c).trans_lt (by
      linarith only [v,x,mem_ball.mp m,sq_nonneg ‖z‖]))
  have b := physical_growth ((iterate_entire c q).mono (subset_univ _)) h.univalent
    (z := quad c z) (by rw [x]; linarith only [v,sq_nonneg ‖z‖])
  have y := physical_growth ((iterate_entire c q).mono (subset_univ _)) (h.univalent.mono u)
    (z := c) (by rwa [dist_comm,x])
  have g := h.radius_bound a t
  rw [iterate_succ_apply] at a
  have o : deriv ((quad c)^[q]) c = dyn c q := (state c c q).2.deriv
  rw [o] at b
  rw [dist_comm c,x,o,a,dist_zero_right,← critical_eq] at y
  rw [derivative_start,critical_step]
  constructor
  · have r := pow_le_pow_left₀ (norm_nonneg _) b.2 2
    linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg ‖z‖),
      mul_le_mul_of_nonneg_right g (norm_nonneg (dyn c q))]
  · have r := mul_le_mul y.1 y.2 (norm_nonneg _) (by positivity)
    linarith only [r]

end Branch

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
