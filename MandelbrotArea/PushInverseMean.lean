module

public import MandelbrotArea.PushBandCauchy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Cauchy testing by a reciprocal power centered inside an escaping disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

namespace Nearby

@[expose] public def test (y : ℂ) (k : ℕ) (z : ℂ) := 1/(z-y)^(k+1)
@[expose] public def localize (y : ℂ) (r : ℝ) (z : ℂ) := y+(r:ℂ)*z
@[expose] public def transform (y : ℂ) (r : ℝ) (k : ℕ) (F : ℂ → ℂ) (z : ℂ) :=
  F (localize y r z) / z^k

public lemma average_one (p : 0 < R) (l : 0 < r) (v : r*R < dist x y)
    (a : ℂ) (k : ℕ) :
    Real.circleAverage (transform y r k (fun z ↦ a/(z-x))) 0 R =
      -((r:ℂ)^k)*(a*test y k x) := by
  let w : ℂ := (r:ℂ)*R/(x-y)
  let P : ℂ → ℂ := fun t ↦ -(a/(x-y))*(t/(R:ℂ))^k
  have n : 0 < ‖x-y‖ := by rw [← dist_eq_norm];exact (mul_pos l p).trans v
  have h : w ∈ ball 0 |(1:ℝ)| := by
    rw [mem_ball_zero_iff,abs_one,show w = _ from rfl,norm_div,div_lt_one n,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg p.le,Real.norm_of_nonneg l.le,
      ← dist_eq_norm]
    exact v
  have b : Differentiable ℂ P := by unfold P;fun_prop
  have j := b.diffContOnCl.circleAverage_smul_div (R:=1) h
  have q : P w = -((r:ℂ)^k)*(a*test y k x) := by
    have d : x-y ≠ 0 := norm_pos_iff.mp n
    have e : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
    unfold P w test
    rw [pow_succ,div_pow,div_pow,mul_pow]
    field_simp
  rw [← q,← j,Real.circleAverage_eq_circleAverage_zero_one (c:=0) (R:=R),
    ← Real.circleAverage_zero_one_congr_inv]
  apply Real.circleAverage_congr_sphere
  intro z m
  have u : z ∉ ball 0 |(1:ℝ)| := by
    rw [mem_sphere] at m
    rw [mem_ball,m]; exact lt_irrefl _
  have g : z-w ≠ 0 := sub_ne_zero.mpr fun e ↦ u (e.symm ▸ h)
  have f : z ≠ 0 := by
    intro e;subst z;exact u (mem_ball_self (by norm_num))
  have e : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have d : x-y ≠ 0 := norm_pos_iff.mp n
  have eq : y+(r:ℂ)*((R:ℂ)*z⁻¹)-x = -(x-y)*(z-w)/z := by
    unfold w; field_simp;ring
  simp only [transform,localize,P,add_zero,sub_zero,smul_eq_mul,eq,div_pow,mul_pow,inv_pow]
  field_simp

end Nearby

end
end MandelbrotArea.Periods.Pushforward
