module

public import MandelbrotArea.PassageLog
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The reciprocal displacement of the exterior parameter map
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}

/-- Parameter as a function of the reciprocal exterior coordinate. -/
@[expose] public def param (z : ℂ) := z⁻¹*pray 2 z

@[expose] public def pole (z : ℂ) := z/(pray 2 z-z*tip)

public lemma exterior (v : z ≠ 0) (m : ‖z‖ < 1) : param z ∉ M := by
  change param z ∈ Mᶜ
  rw [M_eq_multibrot,multibrot_eq_pray]
  refine ⟨z⁻¹,?_,by simp only [param,inv_inv]⟩
  change 1 < ‖z⁻¹‖
  rw [norm_inv,one_lt_inv₀ (norm_pos_iff.mpr v)]
  exact m

public lemma avoids (v : z ≠ 0) (m : ‖z‖ < 1) : param z-tip ≠ 0 :=
  sub_ne_zero.mpr fun t ↦ exterior v m (t.symm ▸ contact_in)

public lemma pole_id (v : z ≠ 0) : pole z = (param z-tip)⁻¹ := by
  rw [pole,show pray 2 z-z*tip = z*(param z-tip) by
    rw [param,mul_sub,mul_inv_cancel_left₀ v],div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ v,one_mul]

public lemma pole_bound (m : ‖z‖ < 1) : ‖pole z‖ ≤ 2+2*Real.log (2/(1-‖z‖)) := by
  have H (x : ℂ) (u : x ∈ ball (0:ℂ) 1) : pray 2 x-x*tip ≠ 0 := by
    by_cases v : x = 0
    · simp [v]
    rw [show pray 2 x-x*tip = x*(param x-tip) by
      rw [param,mul_sub,mul_inv_cancel_left₀ v]]
    exact mul_ne_zero v (avoids v (mem_ball_zero_iff.mp u))
  have q : pole 0 = 0 := by simp [pole]
  refine magnitude (f:=pole) (differentiableOn_id.div
    (pray_analyticOnNhd.differentiableOn.sub (differentiableOn_id.mul
      (differentiableOn_const _))) H) q ?_ m
  intro x u
  by_cases v : x = 0
  · simp [v,q]
  rw [pole_id v]
  exact strip (exterior v (mem_ball_zero_iff.mp u))

public lemma approach (p : 0 < ε) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ z ≠ 0 ∧ ‖param z-tip‖ < ε := by
  have D : tip ∈ closure Mᶜ := by rw [closure_compl];exact contact.2
  obtain ⟨y,j,H⟩ := Metric.mem_closure_iff.mp D _ p
  rw [M_eq_multibrot,multibrot_eq_pray] at j
  obtain ⟨w,r,rfl⟩ := j
  change 1 < ‖w‖ at r
  refine ⟨w⁻¹,by rw [norm_inv];exact inv_lt_one_of_one_lt₀ r,
    inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans r)),?_⟩
  rwa [param,inv_inv,← dist_eq_norm,dist_comm]

end
end MandelbrotArea.Passage
