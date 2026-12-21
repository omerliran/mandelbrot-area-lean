module

public import MandelbrotArea.TraceCompareFinite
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
# Transferring a comparison of two varying measures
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
namespace Compare
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

/-- Compact approximation between two applications of Portmanteau.
The additive constant is paid only once for the whole set. -/
public lemma sandwich {A' : ℝ≥0∞} {L : Filter ℕ} [L.NeBot] {a b : ℕ → Space}
    (o : IsOpen O) (v : K ⊆ O)
    (p : Tendsto a L (𝓝 μ)) (q : Tendsto b L (𝓝 τ))
    (w : ∀ᶠ n in L, ∀ S ⊆ O, IsOpen S →
      (a n : Measure P) S ≤ C * (b n : Measure P) S + B)
    (d : (τ : Measure P) K < A') :
    (μ : Measure P) K ≤ C * A' + B := by
  obtain ⟨U,g,u,y⟩ := K.exists_isOpen_lt_of_lt _ d
  have R : (μ : Measure P) (U ∩ O) ≤ C * A' + B := by
    by_contra! t
    obtain ⟨D,m,h,z⟩ := (u.inter o).exists_lt_isCompact t
    obtain ⟨W,l,s,k⟩ := normal_exists_closure_subset h.isClosed (u.inter o) m
    have j := (FiniteMeasure.limsup_measure_closed_le_of_tendsto q
      (isClosed_closure (s:=W))).trans_lt ((measure_mono (k.trans inter_subset_left)).trans_lt y)
    apply z.not_ge
    refine (measure_mono s).trans (open_bound l p ?_)
    filter_upwards [w,eventually_lt_of_limsup_lt j] with n E F
    exact (E W (subset_closure.trans (k.trans inter_subset_right)) l).trans
      (add_le_add (mul_le_mul_right ((measure_mono subset_closure).trans F.le) _) le_rfl)
  exact (measure_mono (subset_inter g v)).trans R

public theorem compare_limit {L : Filter ℕ} [L.NeBot] {a b : ℕ → Space}
    (o : IsOpen O) (v : K ⊆ O)
    (p : Tendsto a L (𝓝 μ)) (q : Tendsto b L (𝓝 τ))
    (w : ∀ᶠ n in L, ∀ S ⊆ O, IsOpen S →
      (a n : Measure P) S ≤ C * (b n : Measure P) S + B)
    (d : C ≠ ∞) :
    (μ : Measure P) K ≤ C * (τ : Measure P) K + B := by
  have y : Tendsto (fun h ↦ ENNReal.ofReal (radius h)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal shrinking
  have e := tendsto_const_nhds (x:=(τ : Measure P) K) |>.add y
  rw [add_zero] at e
  apply ge_of_tendsto ((ENNReal.Tendsto.const_mul e (Or.inr d)).add tendsto_const_nhds)
  refine Eventually.of_forall fun i ↦ sandwich o v p q w ?_
  exact ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr (Weak.positive i)).ne'
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
