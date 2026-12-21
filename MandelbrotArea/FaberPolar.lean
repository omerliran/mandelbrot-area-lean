module

public import MandelbrotArea.RadialSumInversionExterior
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
# Polar integration of a complex derivative on the disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

/-- Twice the antiholomorphic derivative. -/
@[expose] public def bar (f : ℂ → ℂ) (z : ℂ) :=
  fderiv ℝ f z 1 + I * fderiv ℝ f z I

@[expose] public def turn (t : ℝ) := Complex.exp ((t:ℂ)*I)
@[expose] public def point (x : ℝ × ℝ) := (x.1:ℂ) * turn x.2

public lemma polar_eq (x : ℝ × ℝ) : Complex.polarCoord.symm x = point x := by
  simp [point,turn,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

public lemma point_norm (x : ℝ × ℝ) : ‖point x‖ = |x.1| := by
  rw [← polar_eq,Complex.norm_polarCoord_symm]

public lemma rect (R : ℝ) :
    volume.restrict (Ioo 0 R ×ˢ Ioo (-π) π) =
    volume.restrict (Icc ((0:ℝ),-π) (R,π)) := by
  rw [← Icc_prod_Icc]
  change (volume.prod volume).restrict _ = (volume.prod volume).restrict _
  rw [← Measure.prod_restrict,← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Icc,Measure.restrict_congr_set Ioo_ae_eq_Icc]

public theorem polar (f : ℂ → ℂ) (R : ℝ) :
    (∫ z in ball (0:ℂ) R, f z) =
      ∫ x in Icc ((0:ℝ),-π) (R,π), (x.1:ℂ)*f (point x) := by
  rw [← integral_indicator measurableSet_ball,← Complex.integral_comp_polarCoord_symm,
    polarCoord_target,← rect]
  let T := Ioi (0:ℝ) ×ˢ Ioo (-π) π
  let S := Ioo (0:ℝ) R ×ˢ Ioo (-π) π
  have m : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have l : S ⊆ T := fun _ h ↦ ⟨h.1.1,h.2⟩
  have h (x : ℝ × ℝ) (q : x ∈ T) :
      x.1 • (ball (0:ℂ) R).indicator f (Complex.polarCoord.symm x) =
        S.indicator (fun x ↦ (x.1:ℂ)*f (point x)) x := by
    have p : 0 < x.1 := q.1
    have e : point x ∈ ball (0:ℂ) R ↔ x.1 < R := by
      rw [mem_ball_zero_iff,point_norm,abs_of_pos p]
    rw [polar_eq]
    by_cases z : x.1 < R
    · rw [indicator_of_mem (e.mpr z),indicator_of_mem (show x ∈ S from ⟨⟨p,z⟩,q.2⟩),
        Complex.real_smul]
    rw [indicator_of_notMem (mt e.mp z),indicator_of_notMem
      (show x ∉ S from fun t ↦ z t.1.2),smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h,
    setIntegral_indicator m,inter_eq_right.mpr l]
end
end MandelbrotArea.Faber
