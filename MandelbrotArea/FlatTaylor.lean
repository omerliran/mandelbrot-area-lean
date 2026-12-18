module

public import MandelbrotArea.Addresses
public import MandelbrotArea.DiskZero
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A local second-order bound for a return in a good window

Apply the Schwarz estimate twice to the nonlinear part restricted to
a complex line. Both directions may be nonzero, so the bound also
controls mixed parameter and dynamical perturbations.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Window

variable (W : Window) (s u a b : ℂ)

public lemma flat_dir :
    HasDerivAt (fun z : ℂ ↦ W.flat (s+z*a) (u+z*b)) (W.beta s u*a+W.alpha s u*b) 0 := by
  have d (p v : ℂ) : HasDerivAt (fun z : ℂ ↦ p+z*v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const v).const_add p
  have h := (W.flat_entire (s,u)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 ((d s a).prodMk (d u b)) (by simp)
  rw [linear_expand] at h
  exact h

variable {W s u a b}

/-- Scales are in the parent's coordinates. -/
public lemma Good.taylor (g : W.Good) (hs : ‖s‖ ≤ 3) (hu : ‖u‖ ≤ 12)
    (r : ‖a‖+‖b‖ < 1) :
    ‖W.flat (s+a) (u+b) - W.flat s u - (W.beta s u*a + W.alpha s u*b)‖ ≤
      1/250*(‖a‖+‖b‖)^2 := by
  rcases eq_or_lt_of_le (show 0 ≤ ‖a‖+‖b‖ by positivity) with p|p
  · have x := norm_eq_zero.mp (show ‖a‖ = 0 by linarith [norm_nonneg a,norm_nonneg b])
    have y := norm_eq_zero.mp (show ‖b‖ = 0 by linarith [norm_nonneg a,norm_nonneg b])
    simp [x,y]
  let f (z : ℂ) := W.err (s+z*a,u+z*b) - W.err (s,u)
  have an (z : ℂ) : AnalyticAt ℂ f z :=
    ((W.err_entire _).comp ((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).prod
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const)))).sub analyticAt_const
  have e : f 0 = 0 := by simp [f]
  have k (z : ℂ) (hz : ‖z‖ < 1/(‖a‖+‖b‖)) : ‖f z‖ ≤ 1/500 := by
    have l := (lt_div_iff₀ p).mp hz
    have v : ‖s+z*a‖ ≤ 4 := by
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      nlinarith [norm_nonneg z,norm_nonneg b]
    have w : ‖u+z*b‖ ≤ 16 := by
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      nlinarith [norm_nonneg z,norm_nonneg a]
    apply (norm_sub_le _ _).trans
    linarith [g.approx _ _ v w,g.approx _ _ (show ‖s‖ ≤ 4 by linarith)
      (show ‖u‖ ≤ 16 by linarith)]
  have d (p v : ℂ) : HasDerivAt (fun z : ℂ ↦ p+z*v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const v).const_add p
  have h := (((W.flat_dir s u a b).fun_sub ((d s a).fun_add (d u b))).sub_const
    (W.err (s,u))).deriv
  have t := twice_schwarz ((one_lt_div p).mpr r) an e k
  change deriv f 0 = _ at h
  rw [h,show 2*(1/500:ℝ)/(1/(‖a‖+‖b‖))^2 = 1/250*(‖a‖+‖b‖)^2 by
    field_simp; ring] at t
  convert t using 2
  simp only [f,err,one_mul]
  ring

end Window

end
end MandelbrotArea.Periods.Renorm
