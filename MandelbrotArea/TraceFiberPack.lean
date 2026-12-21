module

public import MandelbrotArea.TraceFiberApart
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

/-!
# Packing all branches of a surviving fiber at once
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
namespace Fiber
open Loose Wide
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {P : ℕ → Set ℂ} {X Y : ℂ → ℝ≥0∞} {B : ℝ≥0∞}

public theorem pack {I : Finset ℂ} {d : ℂ → ℝ}
    (H : ∀ x ∈ I, ‖x‖ ≤ 3 ∧ (quad c)^[n] x = w ∧ Shield c x n b (d x))
    (u : b ≤ 1) : ∑ x ∈ I, (d x)^2 ≤ 16 := by
  have D : (I : Set ℂ).PairwiseDisjoint (fun x ↦ ball x (d x)) := by
    intro x h y k e
    refine Set.disjoint_left.mpr fun z v a ↦ ?_
    obtain ⟨_,p,j⟩ := H x h
    obtain ⟨_,q,l⟩ := H y k
    have i := j.separation (Ne.symm e) (q.trans p.symm)
    have t := l.separation e (p.trans q.symm)
    linarith only [i,t,dist_comm x y,dist_comm x z,dist_triangle x z y,
      mem_ball.mp v,mem_ball.mp a]
  have K : (⋃ x ∈ I, ball x (d x)) ⊆ ball (0:ℂ) 4 := by
    intro z h
    obtain ⟨x,t,v⟩ := mem_iUnion₂.mp h
    obtain ⟨a,_,k⟩ := H x t
    apply mem_ball.mpr
    apply (dist_triangle z x 0).trans_lt
    rw [dist_zero_right]
    linarith only [a,k.size,u,mem_ball.mp v]
  have M := measureReal_mono (μ:=volume) K measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset D (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne),Univalent.Cut.ball_area _ (by norm_num)] at M
  apply le_of_mul_le_mul_right _ Real.pi_pos
  rw [Finset.sum_mul,show (16:ℝ) = 4^2 by norm_num]
  apply le_trans (le_of_eq _) M
  exact Finset.sum_congr rfl fun x e ↦
    (Univalent.Cut.ball_area _ (H _ e).2.2.radius.le).symm

@[expose] public def fee (c : ℂ) (n : ℕ) (x : ℂ) :=
  ENNReal.ofReal ((‖mulAt c x n‖⁻¹)^2)

public lemma fee_borel (c : ℂ) (n : ℕ) : Measurable (fee c n) :=
  ((((vertical n).comp (continuous_const.prodMk continuous_id)).norm.measurable.inv).pow_const
    (2:ℕ)).ennreal_ofReal
end Fiber
end Tube

end
end MandelbrotArea.Periods.Backward
