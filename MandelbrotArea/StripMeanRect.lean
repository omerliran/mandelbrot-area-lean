module

public import MandelbrotArea.StripMeanBasic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# The increment of horizontal integrals in a strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {f : ℂ → ℂ} {h p q s t : ℝ}

/-- The translation increment gives the difference of the two vertical
integrals. Cauchy's rectangle identity then compares the horizontal ones. -/
public theorem StripShift.rect (d : StripShift f h p q) (u : s ∈ Ioo 0 h) (v : t ∈ Ioo 0 h) :
    (∫ x : ℝ in 0..p, f ((x:ℂ)+(t:ℂ)*Complex.I)) -
      (∫ x : ℝ in 0..p, f ((x:ℂ)+(s:ℂ)*Complex.I)) =
        Complex.I * ((t:ℂ)-s) * q := by
  have inside : uIcc s t ⊆ Ioo 0 h := OrdConnected.uIcc_subset inferInstance u v
  have side (r : ℝ) : IntervalIntegrable
      (fun y : ℝ => f ((r:ℂ)+(y:ℂ)*Complex.I)) volume s t :=
    (d.reg.continuousOn.comp (f := fun y : ℝ => (r:ℂ)+(y:ℂ)*Complex.I)
      (by fun_prop) (fun _ i => line_mem (inside i) r)).intervalIntegrable
  have diff : (∫ y : ℝ in s..t, f ((p:ℂ)+(y:ℂ)*Complex.I)) -
      (∫ y : ℝ in s..t, f (((0:ℝ):ℂ)+(y:ℂ)*Complex.I)) = ((t:ℂ)-s)*q := by
    rw [← intervalIntegral.integral_sub (side p) (side 0),
      intervalIntegral.integral_congr (g := fun _ => (q:ℂ)), intervalIntegral.integral_const,
      Complex.real_smul, Complex.ofReal_sub]
    intro y i
    have e := d.step _ (line_mem (inside i) 0)
    simpa only [Complex.ofReal_zero, zero_add, add_comm (p:ℂ), e, add_sub_cancel_left] using
      congrArg (fun z => z - f (((0:ℝ):ℂ)+(y:ℂ)*Complex.I)) e
  let a := (s:ℂ)*Complex.I
  let b := (p:ℂ)+(t:ℂ)*Complex.I
  have ar : a.re = 0 := by simp [a]
  have ai : a.im = s := by simp [a]
  have br : b.re = p := by simp [b]
  have bi : b.im = t := by simp [b]
  have hol : DifferentiableOn ℂ f (uIcc a.re b.re ×ℂ uIcc a.im b.im) := by
    rw [ai, bi]
    exact d.reg.differentiableOn.mono fun _ i => inside (Complex.mem_reProdIm.mp i).2
  have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f a b hol
  rw [ar, ai, br, bi, smul_eq_mul, smul_eq_mul] at rect
  linear_combination Complex.I * diff - rect

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
