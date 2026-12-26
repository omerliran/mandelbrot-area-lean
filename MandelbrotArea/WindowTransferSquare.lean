module

public import MandelbrotArea.WindowTransferPolynomial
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Exact doubling of zero multiplicity on a single critical fiber
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N K : ℕ} {D E V : Set ℂ} {x y z a c : ℂ} {L δ : ℝ} {P Q : ℂ[X]}

/-- The secant product after the initial critical step. -/
@[expose] public def secants (x z : ℂ) : ℕ → ℂ
  | 0 => 1
  | m+1 => ((quad x)^[m+1] z + critical m x) * secants x z m

public lemma difference (x z : ℂ) (m : ℕ) :
    (quad x)^[m+1] z - critical m x = z^2 * secants x z m := by
  induction m with
  | zero => simp [secants,critical,quad]
  | succ m h =>
    rw [iterate_succ_apply',critical,secants]
    change ((quad x)^[m+1] z)^2 + x - (critical m x ^ 2 + x) = _
    linear_combination ((quad x)^[m+1] z + critical m x)*h

public lemma secants_zero (x : ℂ) (m : ℕ) : secants x 0 m = dyn x m := by
  induction m with
  | zero => simp [secants,dyn,orbit]
  | succ m h =>
    rw [secants,← eval_critical,eval_succ,h,dyn_succ,two_mul]

public lemma orbit_analytic {f : ℂ → ℂ} (t : AnalyticAt ℂ f x) (n : ℕ) :
    AnalyticAt ℂ (fun y => (quad y)^[n] (f y)) x := by
  induction n with
  | zero => exact t
  | succ n ih =>
    simp only [iterate_succ_apply',quad]
    exact (ih.pow 2).add analyticAt_id

public lemma secants_analytic {f : ℂ → ℂ} (t : AnalyticAt ℂ f x) (m : ℕ) :
    AnalyticAt ℂ (fun y => secants y (f y) m) x := by
  induction m with
  | zero => exact analyticAt_const
  | succ m ih =>
    simp only [secants]
    exact ((orbit_analytic t (m+1)).add ((critical_entire m).analyticAt x)).mul ih

/-- Only the critical point maps to the first critical value along
this part of the itinerary. This is a finite test in the original plane. -/
@[expose] public def Single (m j : ℕ) (x : ℂ) : Prop :=
  (quad x)^[m+1] (((quad x)^[m+1])^[j] 0) = critical m x →
    ((quad x)^[m+1])^[j] 0 = 0

/-- The previous mark occurs squared, with an analytic unit at the
given parameter, even for a multiple zero of that previous mark. -/
public theorem double_order (v : Marked m x) (s : Single m j x) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, (mark m (j+1) - mark m 1).eval y = ((mark m j).eval y)^2 * f y := by
  let Z (y : ℂ) := ((quad y)^[m+1])^[j] 0
  have h : dyn x m ≠ 0 := dyn_before_return v.1
  have u : AnalyticAt ℂ Z x := by
    simp only [Z,← iterate_mul]
    exact orbit_analytic analyticAt_const _
  have a : AnalyticAt ℂ (fun y => dyn y m) x := by
    simpa only [eval_scale] using (scale m).differentiable.analyticAt x
  have b : secants x (Z x) m ≠ 0 := by
    intro e
    have w := difference x (Z x) m
    rw [e,mul_zero] at w
    have o : Z x = 0 := s (sub_eq_zero.mp w)
    rw [o,secants_zero] at e
    exact h e
  refine ⟨_,(secants_analytic u m).div a h,div_ne_zero b h,?_⟩
  filter_upwards [a.continuousAt.eventually_ne h] with y hy
  rw [eval_sub,eval_mark,mark_one,eval_mark,iterate_succ_apply',← mul_sub,difference]
  change dyn y m * (Z y ^ 2 * secants y (Z y) m) =
    (dyn y m * Z y) ^ 2 * (secants y (Z y) m / dyn y m)
  field_simp

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
