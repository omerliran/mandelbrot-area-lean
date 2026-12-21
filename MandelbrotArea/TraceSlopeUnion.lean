module

public import MandelbrotArea.TraceSlopeContent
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

/-!
# Gluing bounds on two open sets without overlap loss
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
namespace Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p : P} {I : Filter ℕ}

variable {ν : Measure P} {F : ℕ → Measure P} {J : Ultrafilter ℕ} {X Y : Set P}

public lemma union_lower [IsFiniteMeasure ν] (v : IsOpen X) (v' : IsOpen Y)
    (x : lower J F ν X) (y : lower J F ν Y) : lower J F ν (X ∪ Y) := by
  intro O u g
  have w (D : Set P) (d : D ⊆ O ∩ X) (k : IsCompact D) :
      ν D + ν (O \ X) ≤ content J F O := by
    obtain ⟨A,o,h,l⟩ := normal_exists_closure_subset k.isClosed (g.inter v) d
    have m : A ⊆ O ∩ X := subset_closure.trans l
    have j : IsOpen ((O ∩ Y) \ closure A) := (g.inter v').sdiff isClosed_closure
    have r : O \ X ⊆ (O ∩ Y) \ closure A :=
      fun _ p ↦ ⟨⟨p.1,(u p.1).resolve_left p.2⟩,fun a ↦ p.2 (l a).2⟩
    have P := (measure_mono h).trans (x A (m.trans inter_subset_right) o)
    have Q := (measure_mono r).trans (y _ (sdiff_subset.trans inter_subset_right) j)
    refine (add_le_add P Q).trans (separate_sets J F ?_ j.measurableSet ?_)
    · exact disjoint_left.mpr fun _ e b ↦ b.2 (subset_closure e)
    exact union_subset (m.trans inter_subset_left) (sdiff_subset.trans inter_subset_left)
  have l : ν (O \ X) ≤ content J F O := by
    simpa using w ∅ (empty_subset _) isCompact_empty
  have z : ν (O ∩ X) ≤ content J F O - ν (O \ X) := by
    by_contra! i
    obtain ⟨D,d,k,a⟩ := (g.inter v).exists_lt_isCompact i
    exact a.not_ge (ENNReal.le_sub_of_add_le_right (measure_ne_top ν _) (w D d k))
  rw [← measure_inter_add_sdiff O v.measurableSet]
  exact (add_le_add z le_rfl).trans (le_of_eq (tsub_add_cancel_of_le l))
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
