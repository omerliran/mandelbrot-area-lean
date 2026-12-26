module

public import MandelbrotArea.StationaryBranch
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Affine coordinates at a cycle mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ} {ρ σ L C : ℝ} {R₀ : ℕ → ℝ}

/-- A real-scale affine chart. -/
@[expose] public def chart (x : ℂ) (r : ℝ) (w : ℂ) := x + (r:ℂ)*w

/-- The inverse coordinate centered on a mark. -/
@[expose] public def coord (x : ℂ) (r : ℝ) (w : ℂ) := (w-x)/(r:ℂ)

@[simp] public lemma chart_zero (x : ℂ) (r : ℝ) : chart x r 0 = x := by simp [chart]
@[simp] public lemma coord_self (x : ℂ) (r : ℝ) : coord x r x = 0 := by simp [coord]

@[simp] public lemma chart_coord (x w : ℂ) (p : 0 < r) :
    chart x r (coord x r w) = w := by
  rw [chart,coord,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]

@[simp] public lemma coord_chart (x w : ℂ) (p : 0 < r) :
    coord x r (chart x r w) = w := by
  rw [coord,chart,add_sub_cancel_left,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]

public lemma chart_injective (x : ℂ) (p : 0 < r) : Injective (chart x r) :=
  (show LeftInverse (coord x r) (chart x r) from fun _ ↦ coord_chart _ _ p).injective

public lemma coord_injective (x : ℂ) (p : 0 < r) : Injective (coord x r) :=
  (show LeftInverse (chart x r) (coord x r) from fun _ ↦ chart_coord _ _ p).injective

public lemma chart_analytic (x : ℂ) (r : ℝ) (w : ℂ) : AnalyticAt ℂ (chart x r) w :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

public lemma coord_analytic (x : ℂ) (r : ℝ) (w : ℂ) : AnalyticAt ℂ (coord x r) w :=
  (analyticAt_id.sub analyticAt_const).div_const

public lemma chart_deriv (x : ℂ) (r : ℝ) (w : ℂ) :
    HasDerivAt (chart x r) (r:ℂ) w := by
  have h := ((hasDerivAt_id' w).const_mul (r:ℂ)).const_add x
  rw [mul_one] at h
  exact h

public lemma coord_deriv (x : ℂ) (r : ℝ) (w : ℂ) :
    HasDerivAt (coord x r) (1/(r:ℂ)) w :=
  ((hasDerivAt_id' w).sub_const x).div_const _

public lemma chart_dist (x y w : ℂ) (p : 0 < r) :
    dist (chart x r y) (chart x r w) = r * dist y w := by
  rw [chart,chart,dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg p.le]

public lemma coord_dist (x y w : ℂ) (p : 0 < r) :
    dist (coord x r y) (coord x r w) = dist y w / r := by
  rw [coord,coord,dist_eq_norm,dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,
    Complex.norm_real,Real.norm_of_nonneg p.le]

public lemma chart_center (x w : ℂ) (p : 0 < r) :
    dist (chart x r w) x = r*‖w‖ := by simpa using chart_dist x w 0 p

public lemma coord_norm (x w : ℂ) (p : 0 < r) :
    ‖coord x r w‖ = dist w x / r := by simpa using coord_dist x w x p

end
end MandelbrotArea.Periods.Stationary
