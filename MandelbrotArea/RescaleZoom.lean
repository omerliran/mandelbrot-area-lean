module

public import MandelbrotArea.RescaleNormalized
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Rescaling derivative estimates on a complex disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

/-- View the function on a disk of radius R at target scale B. -/
@[expose] public def zoom (f : ℂ → ℂ) (a : ℂ) (R B : ℝ) (z : ℂ) :=
  f (a + R*z)/B

public lemma zoom_ana (u : AnalyticOnNhd ℂ f univ) :
    AnalyticOnNhd ℂ (zoom f a R B) univ := fun _ _ ↦
  ((u _ (mem_univ _)).comp (f:=fun z : ℂ ↦ a+R*z)
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).div_const

public lemma zoom_value (d : 0 < B) :
    ‖zoom f a R B z‖ = ‖f (a+R*z)‖/B := by
  rw [zoom,norm_div,Complex.norm_real,Real.norm_of_nonneg d.le]

public lemma zoom_slope (u : AnalyticOnNhd ℂ f univ) (p : 0 < R) (d : 0 < B) :
    ‖deriv (zoom f a R B) z‖ = R*‖deriv f (a+R*z)‖/B := by
  have b : HasDerivAt (fun z : ℂ ↦ a+R*z) R z := by
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul (R:ℂ)).const_add a)
  have y := ((u _ (mem_univ _)).differentiableAt.hasDerivAt.comp z b).div_const (B:ℂ)
  have e : deriv (zoom f a R B) z = _ := y.deriv
  rw [e,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg d.le,Real.norm_of_nonneg p.le,mul_comm]

public lemma zoom_point (p : 0 < R) (t : dist x a ≤ r*R) :
    ∃ z : ℂ, dist z 0 ≤ r ∧ a + R*z = x := by
  refine ⟨(x-a)/R,?_,by rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),
    add_sub_cancel]⟩
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
    ← dist_eq_norm,div_le_iff₀ p]
  exact t

public lemma zoom_disk (p : 0 < R) (v : z ∈ closedBall (0:ℂ) 1) :
    a+R*z ∈ closedBall a R := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg p.le]
  exact mul_le_of_le_one_right p.le (mem_closedBall_zero_iff.mp v)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
