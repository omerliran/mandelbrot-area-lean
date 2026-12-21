module

public import MandelbrotArea.TraceLiftProduct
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# No loss of vertical mass at the boundary of the testing box
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Lift
open Compare
open Faber.Harmonic (angles)
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {φ ψ : P → ℝ} {p : P} {χ : ℂ → ℝ}
variable {ν : Measure P}

@[expose] public def rim : Set P := {p | ‖p.1‖ < 3 ∧ 3 < ‖p.2‖}

public lemma open_rim : IsOpen rim :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_const continuous_snd.norm)

public theorem escape (n : ℕ) : (component unit_fiber n : Measure P) rim = 0 := by
  change Directional.sequence fiber n rim = 0
  rw [sequence_apply _ _ open_rim.measurableSet]
  refine le_zero_iff.mp (le_trans (lintegral_mono_ae ?_)
    (le_of_eq (lintegral_zero (μ:=(volume : Measure P).restrict (rim ∩ box)))))
  filter_upwards [ae_restrict_mem (open_rim.measurableSet.inter compact_box.measurableSet)]
    with p v
  have A : ¬‖(quad p.1)^[n] p.2‖ ≤ 1 := fun q ↦ v.1.2.not_ge
    (start (confined v.1.1.le le_rfl q))
  apply (fiber_point n p).trans
  simp [uncurry,phase,diskMass,A]

public theorem vertical_box (H : System μ V) :
    ∀ᵐ p ∂(vert V).restrict over, p ∈ interior box := by
  obtain ⟨L,l,_,_,w⟩ := H.joint
  have A : vert V rim ≤ 0 :=
    open_bound open_rim (w _ unit_fiber) (Eventually.of_forall fun n ↦ (escape n).le)
  have W : ∀ᵐ p ∂vert V, p ∉ rim := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using le_zero_iff.mp A
  filter_upwards [ae_restrict_mem measurable_over,ae_restrict_of_ae W] with p t v
  have B : ‖p.1‖ ≤ 2 := critical_bound t.1 0
  have D : ‖p.2‖ ≤ 3 := le_of_not_gt fun h ↦ v ⟨by linarith,h⟩
  rw [box,interior_prod_eq]
  exact ⟨ball_subset_interior_closedBall (mem_ball_zero_iff.mpr (by linarith)),
    ball_subset_interior_closedBall (mem_ball_zero_iff.mpr (by linarith))⟩

public theorem angular_box : ∀ᵐ p ∂angular, p ∈ interior box := by
  unfold angular
  refine (ae_map_iff measurable_endpoint.aemeasurable isOpen_interior.measurableSet).mpr ?_
  unfold rays
  refine (Measure.ae_prod_iff_ae_ae (measurable_endpoint isOpen_interior.measurableSet)).mpr ?_
  filter_upwards [ae_restrict_mem M_measurable] with c h
  filter_upwards [Shore.boundary h] with θ b
  have B : ‖c‖ ≤ 2 := critical_bound h 0
  rw [box,interior_prod_eq]
  exact ⟨ball_subset_interior_closedBall (mem_ball_zero_iff.mpr (B.trans_lt (by norm_num))),
    ball_subset_interior_closedBall (mem_ball_zero_iff.mpr (b.2.trans_lt (by norm_num)))⟩
end Lift
end Tube

end
end MandelbrotArea.Periods.Backward
