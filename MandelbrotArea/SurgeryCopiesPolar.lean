module

public import MandelbrotArea.SurgeryCopiesLocal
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Realizing the polar distortion estimate on rescaled charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

public lemma Smooth.local_smooth (s : Smooth K h) (p : ‖a‖ ≤ 5/4) :
    ContDiffOn ℝ 1 (⇑((localMap a).trans h)) (closedBall 0 4) := by
  have d : ContDiff ℝ 1 (⇑(localMap a)) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  exact s.regular.comp d.contDiffOn (fun _ u ↦ local_lt p u)

public theorem Smooth.polar (s : Smooth K h) (p : ‖a‖ ≤ 5/4) :
    Distortion.Regular ((localMap a).trans h) (1/4) (fun _ ↦ K) := by
  have e := Estimate.constant (1/4) s.nonneg
  have d := s.local_smooth p
  have l (x : ℝ) (b : 0 ≤ x) (c : x ≤ 4) (t : ℝ) :
      circleMap 0 x t ∈ closedBall (0:ℂ) 4 :=
    mem_closedBall_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp
      (circleMap_mem_sphere _ b t)).trans_le c)
  have y : ∀ᵐ z ∂volume.restrict (Distortion.band (1/4)), z ∈ ball (0:ℂ) 4 :=
    (ae_restrict_mem (Distortion.band_measurable _)).mono fun _ u ↦
      mem_ball_zero_iff.mpr u.2
  refine ⟨?_,?_,?_,e.cost,e.nonneg,y.mono fun _ u ↦ s.local_dilation p
    (ball_subset_closedBall u)⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x u
    apply ContDiffOn.absolutelyContinuousOnInterval
    have v : ContDiff ℝ 1 (circleMap 0 x) := contDiff_circleMap _ _
    exact d.comp v.contDiffOn (fun t _ ↦ l x (le_trans (by norm_num) u.1.le) u.2.le t)
  · refine Eventually.of_forall fun t ↦ ?_
    apply ContDiffOn.absolutelyContinuousOnInterval
    have v : ContDiff ℝ 1 (fun x ↦ circleMap 0 x t) :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    refine d.comp v.contDiffOn fun x u ↦ ?_
    rw [uIcc_of_le (by norm_num : (1:ℝ)/4/2 ≤ 4)] at u
    exact l x (le_trans (by norm_num) u.1) u.2 t
  exact y.mono fun _ u ↦ (d.differentiableOn one_ne_zero).differentiableAt
    (closedBall_mem_nhds_of_mem u)
end Copies
end
end MandelbrotArea.Periods.Surgery
