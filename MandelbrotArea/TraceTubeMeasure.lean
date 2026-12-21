module

public import MandelbrotArea.TraceTubeSummable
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

/-!
# The two-variable measure and a uniform tube theorem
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

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

@[expose] public def near (S : Set ℂ) (Z : ℂ → ℂ) (r : ℝ) :=
  {p : ℂ × ℂ | p.1 ∈ S ∧ dist p.2 (Z p.1) < r}

public lemma near_borel (b : MeasurableSet S) (a : Measurable f) (r : ℝ) :
    MeasurableSet (near S f r) :=
  (measurable_fst b).inter (measurableSet_lt
    (measurable_snd.dist (a.comp measurable_fst)) measurable_const)

public theorem fiberwise (b : MeasurableSet S) (a : Measurable f) (r : ℝ)
    (g : ℂ → ℂ → ℝ≥0∞) (k : Measurable (uncurry g)) :
    (∫⁻ x in near S f r, uncurry g x ∂(volume.prod volume)) =
       ∫⁻ c in S, ∫⁻ z in ball (f c) r, g c z := by
  have D := near_borel b a r
  rw [← lintegral_indicator D,lintegral_prod _ (k.indicator D).aemeasurable,
    ← lintegral_indicator b]
  apply lintegral_congr
  intro c
  by_cases l : c ∈ S
  · rw [indicator_of_mem l,← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro z
    simp [Set.indicator,near,l,mem_ball]
  simp [Set.indicator,near,l]

/-- Scalar measure before smoothing. The two Jacobians use distinct
variables, differentiated before restriction to the pulled-back disk. -/
@[expose] public def field (n : ℕ) (x : ℂ × ℂ) :=
  ((2:ℝ≥0∞)^n)⁻¹ * (uncurry (param n) x + uncurry (phase n) x)

@[expose] public def mass (n : ℕ) : Measure (ℂ × ℂ) :=
  (volume.prod volume).withDensity (field n)

public lemma measurable_field (n : ℕ) : Measurable (field n) :=
  measurable_const.mul ((measurable_param n).add (measurable_phase n))

public theorem both (u : 0 < h) (b : MeasurableSet S)
    (s : ∀ c ∈ S, NoShort c (depth h)) (e : ∀ c ∈ S, ‖c‖ ≤ 3)
    (l : depth h ≤ n) (a : Measurable f) :
    mass n (near S f (radius h)) ≤
      2 * (ENNReal.ofReal (envelope h) * NNReal.pi ^ 2) := by
  rw [mass,withDensity_apply _ (near_borel b a _)]
  simp only [field]
  rw [lintegral_const_mul' _ _ (by finiteness),
    lintegral_add_left (measurable_param n),fiberwise b a _ _ (measurable_param n),
    fiberwise b a _ _ (measurable_phase n)]
  apply le_trans (mul_le_mul_right (add_le_add (tube u s e l f)
    (phase_tube u s e l f)) _)
  rw [mul_assoc,← mul_add,ENNReal.inv_mul_cancel_left (by positivity) (by finiteness),
    two_mul]
end Tube

end
end MandelbrotArea.Periods.Backward
