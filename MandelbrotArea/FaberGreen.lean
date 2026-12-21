module

public import MandelbrotArea.FaberField
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Green's formula for complex-valued fields on disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

public lemma bar_cont (a : ContDiffAt ℝ 1 f z) : ContinuousAt (bar f) z := by
  have b := a.continuousAt_fderiv one_ne_zero
  exact (b.clm_apply continuousAt_const).add
    (continuousAt_const.mul (b.clm_apply continuousAt_const))

public lemma flux (a : DifferentiableAt ℝ f (point x)) :
    DifferentiableAt ℝ (radial f) x ∧ DifferentiableAt ℝ (angular f) x := by
  obtain ⟨P,Q,F,G,_⟩ := coord x
  have H := a.comp x F.differentiableAt
  exact ⟨F.differentiableAt.mul H,(G.differentiableAt.const_mul I).mul H⟩

public lemma ends (f : ℂ → ℂ) (t : ℝ) :
    angular f (t,π) = angular f (t,-π) := by
  simp [angular,point,turn,neg_mul,Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I]

/-- Green's formula on a disk with no regularity hypothesis outside it. -/
public theorem green (r₀ : 0 ≤ R) (a : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ 1 f z) :
    (∫ z in ball (0:ℂ) R, bar f z) = ∫ t in -π..π, radial f (R,t) := by
  let J := Icc ((0:ℝ),-π) (R,π)
  have D (x) (hx : x ∈ J) := a (point x) (by
    rw [mem_closedBall_zero_iff,point_norm,abs_of_nonneg (show 0 ≤ x.1 from hx.1.1)]
    exact hx.2.1)
  have F (x) (hx : x ∈ J) := flux ((D x hx).differentiableAt one_ne_zero)
  have H : ContinuousOn (fun x ↦ (x.1:ℂ)*bar f (point x)) J := by
    intro p y
    have A : ContinuousAt point p := by unfold point turn;fun_prop
    exact (ContinuousAt.mul (by fun_prop) ((bar_cont (D _ y)).comp A)).continuousWithinAt
  have E : EqOn (fun x ↦ fderiv ℝ (radial f) x (1,0) + fderiv ℝ (angular f) x (0,1))
      (fun x ↦ (x.1:ℂ)*bar f (point x)) J :=
    fun p y ↦ field ((D _ y).differentiableAt one_ne_zero)
  have K : Ioo (0:ℝ) R ×ˢ Ioo (-π) π ⊆ J := fun _ y ↦
    ⟨⟨y.1.1.le,y.2.1.le⟩,⟨y.1.2.le,y.2.2.le⟩⟩
  have L := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (radial f) (angular f)
    (fderiv ℝ (radial f)) (fderiv ℝ (angular f)) (0,-π) (R,π)
    ⟨r₀,neg_le_self Real.pi_pos.le⟩
    (fun x y ↦ (F _ y).1.continuousAt.continuousWithinAt)
    (fun x y ↦ (F _ y).2.continuousAt.continuousWithinAt)
    (fun x y ↦ (F _ (K y)).1.hasFDerivAt) (fun x y ↦ (F _ (K y)).2.hasFDerivAt)
    (H.congr E).integrableOn_Icc
  have B (t : ℝ) : radial f (0,t) = 0 := by simp [radial,point]
  rw [polar,← setIntegral_congr_fun measurableSet_Icc E]
  simpa only [ends,B,sub_self,zero_add,intervalIntegral.integral_zero,sub_zero] using L
end
end MandelbrotArea.Faber
