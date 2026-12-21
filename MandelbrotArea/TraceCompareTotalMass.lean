module

public import MandelbrotArea.TraceCompareSplit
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
# Power control for the full trace and its dominated measures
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

public lemma total_mass (H : System μ V) (v : K ⊆ Wide.domain) :
    (vert V).real K ≤ 32*squarePi := by
  have E := ((H.repr fiber unit_fiber).dominated K).trans
    ((measure_mono v).trans (Wide.size H.trace))
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,squarePi,measureReal_def,vert]
    using ENNReal.toReal_mono (by finiteness) E

public lemma sum_bound (H : System μ V) (K : Set P) :
    (μ : Measure P).real K ≤ 4 * max ((horiz V).real K) ((vert V).real K) := by
  rw [measureReal_def,decomposition H,Measure.add_apply,Measure.add_apply,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  change (horiz V).real K + (vert V).real K + ((horiz V).real K + (vert V).real K) ≤ _
  linarith only [le_max_left ((horiz V).real K) ((vert V).real K),
    le_max_right ((horiz V).real K) ((vert V).real K)]

public theorem trace_power (p q : ℕ) (u : 0 < q) (e : 257*q < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Space} {V : Family}, System μ V →
      ∀ {K : Set P}, K ⊆ Wide.domain →
        (μ : Measure P).real K ^ p ≤ C * (vert V).real K ^ q := by
  obtain ⟨C,a,T⟩ := power p q u e
  let L := max C ((32*squarePi)^(p-q))
  have l : 0 < L := a.trans_le (le_max_left ..)
  refine ⟨4^p*L,by positivity,?_⟩
  intro μ V H K k
  refine (pow_le_pow_left₀ measureReal_nonneg (sum_bound H K) p).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ((vert V).real K) ((horiz V).real K) with t|t
  · rw [max_eq_left t]
    exact (T H k).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg measureReal_nonneg _))
  rw [max_eq_right t]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg measureReal_nonneg _))
  have w := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ measureReal_nonneg (total_mass H k) (p-q))
    (pow_nonneg (measureReal_nonneg (μ:=vert V) (s:=K)) q)
  rwa [← pow_add,Nat.sub_add_cancel (by omega : q ≤ p)] at w

/-- No system needs to be supplied for the estimate on parameter sets. -/
public theorem trace_area (p q : ℕ) (u : 0 < q) (e : 257*q < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Space}, Limit μ →
      ∀ {S : Set ℂ}, S ⊆ ball 0 3 →
        (μ : Measure P).real (S ×ˢ (univ : Set ℂ)) ^ p ≤ C * volume.real S ^ q := by
  obtain ⟨C,a,T⟩ := trace_power p q u e
  refine ⟨C*(NNReal.pi:ℝ)^q,mul_pos a (pow_pos Real.pi_pos _),?_⟩
  intro μ A S v
  obtain ⟨V,H⟩ := assemble A
  have y := (measure_mono (μ:=volume) v).trans_lt measure_ball_lt_top
  have g : (vert V).real (S ×ˢ (univ : Set ℂ)) ≤ (NNReal.pi:ℝ) * volume.real S := by
    have z := ENNReal.toReal_mono (show (NNReal.pi:ℝ≥0∞)*volume S ≠ ∞
      from ENNReal.mul_ne_top ENNReal.coe_ne_top y.ne) (project H)
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at z
    exact z
  refine (T H (K:=S ×ˢ univ) (fun _ k ↦ v k.1)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg g q) a.le
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
