module

public import MandelbrotArea.ScalarInfima
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The derivative at zero of a finite expression

Use the elementary primitive at logarithmic scale. Multiplication by x
makes the value at zero unambiguous, and the vanishing of the density
makes the two-sided derivative continuous there. Differentiation at
this exceptional input is an extra operation.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

/-- For nonzero x, use the logarithmic scale log(1 + 1/x²)/8.
Lean assigns zero at x = 0. Only the values off zero are used. -/
@[expose] public def clock (x : ℝ) := Real.log (1+(x^2)⁻¹)/8
@[expose] public def lift (p : ℝ → ℝ) (x : ℝ) := x*p (clock x)

variable {p g : ℝ → ℝ} {S x : ℝ}

@[simp] public lemma lift_zero (p : ℝ → ℝ) : lift p 0 = 0 := by simp [lift]

public lemma clock_pos (h : x ≠ 0) : 0 < clock x := by
  have u : 0 < (x^2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero h)
  exact div_pos (Real.log_pos (by linarith)) (by norm_num)

public lemma clock_tendsto : Tendsto clock (𝓝[≠] (0:ℝ)) atTop := by
  have s : Tendsto (fun x : ℝ ↦ x^2) (𝓝[≠] 0) (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (((show Tendsto (fun x : ℝ ↦ x) (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).pow 2).mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ ↦ x^2) (𝓝[≠] 0) (𝓝 ((0:ℝ)^2)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sq_pos_of_ne_zero (show x ≠ 0 from hx)
  have t : Tendsto (fun x : ℝ ↦ 1+(x^2)⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one)
      (tendsto_inv_nhdsGT_zero.comp s)
  exact (Real.tendsto_log_atTop.comp t).atTop_div_const (by norm_num : (0:ℝ) < 8)

public lemma clock_derivative (h : x ≠ 0) :
    HasDerivAt clock (-1/(4*x*(1+x^2))) x := by
  have b := ((hasDerivAt_id' x).fun_pow 2).inv (pow_ne_zero 2 h)
  have v : 0 < 1+(x^2)⁻¹ := by positivity
  apply (((b.const_add 1).log v.ne').div_const 8).congr_deriv
  have u : 0 < 1+x^2 := by positivity
  dsimp
  field_simp
  ring

namespace EndValue
variable (v : EndValue S p g)
include v

public theorem origin : HasDerivAt (lift p) S 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (v.2.2.2.2.2.comp clock_tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  simp [lift,hx]

public lemma away (h : x ≠ 0) :
    HasDerivAt (lift p) (p (clock x)-g (clock x)/(4*(1+x^2))) x := by
  have d := (v.2.2.2.2.1 (clock x) (clock_pos h)).comp x (clock_derivative h)
  apply ((hasDerivAt_id' x).mul d).congr_deriv
  have t : 0 < 1+x^2 := by positivity
  dsimp
  field_simp
  ring

public theorem smooth : ContDiff ℝ 1 (lift p) := by
  rw [contDiff_one_iff_deriv,continuous_iff_continuousAt]
  constructor
  · intro x
    by_cases h : x = 0
    · exact h.symm ▸ v.origin.differentiableAt
    · exact (v.away h).differentiableAt
  intro x
  by_cases h : x = 0
  · subst x
    rw [← continuousWithinAt_compl_self,ContinuousWithinAt,v.origin.deriv]
    have e : Tendsto (fun x : ℝ ↦ 4*(1+x^2)) (𝓝[≠] 0) (𝓝 (4*(1+(0:ℝ)^2))) :=
      (show Continuous (fun x : ℝ ↦ 4*(1+x^2)) from by fun_prop).continuousWithinAt
    have w := (v.2.2.2.2.2.comp clock_tendsto).sub
      ((v.1.2.2.1.comp clock_tendsto).div e (by norm_num))
    rw [zero_div,sub_zero] at w
    apply w.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (v.away (show y ≠ 0 from hy)).deriv.symm
  have a := (clock_derivative h).continuousAt
  have b := v.2.1.continuous.continuousAt.comp a
  have e := (v.1.1.continuous.continuousAt.comp a).div
    (show ContinuousAt (fun x : ℝ ↦ 4*(1+x^2)) x from by fun_prop) (by dsimp; positivity)
  apply (b.sub e).congr
  filter_upwards [eventually_ne_nhds h] with y hy using (v.away hy).deriv.symm

end EndValue

end
end MandelbrotArea.ArithmeticTerm
