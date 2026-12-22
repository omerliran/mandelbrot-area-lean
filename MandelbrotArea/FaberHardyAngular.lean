module

public import MandelbrotArea.FaberHardyPoint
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
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Integration of the complete mixed row products
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Hardy
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {a t y : ℂ} {p : ℝ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

public theorem kernel_integrals (j l q : ℕ) :
    HasSum (fun k ↦ ∫ θ in angles, kernel j l q k θ)
      (∫ θ in angles, if l=j then conj (spin q θ) else 0) := by
  have t := (row_total j).and (row_total l)
  let V (k : ℕ) (θ : ℝ) := massAt j k θ + massAt l k θ
  have v : ∀ᵐ θ ∂volume.restrict angles, HasSum (fun k ↦ V k θ)
      (2*j+1+(2*(l:ℝ)+1)) := t.mono fun _ e ↦ e.1.add e.2
  refine hasSum_integral_of_dominated_convergence V ?_
    (fun k ↦ Eventually.of_forall fun θ ↦ bounded j l q k θ)
    (v.mono fun _ a ↦ a.summable) ?_ (pointwise j l q)
  · intro k
    have s : Continuous (spin q) := (continuous_circleMap _ _).pow q
    exact (rim_measurable k l).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (s.aestronglyMeasurable.mul (rim_measurable j k)))
  · have g : IntegrableOn (fun _ ↦ 2*j+1+(2*(l:ℝ)+1)) angles :=
      integrableOn_const (by rw [angles,Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
    exact g.congr (v.mono fun _ a ↦ a.tsum_eq.symm)

public lemma mode (q : ℕ) :
    (∫ θ in angles, conj (spin q θ)) = (2*π:ℝ) • (if q=0 then (1:ℂ) else 0) := by
  unfold spin
  rw [angular (fun z ↦ conj (z^q))]
  by_cases v : q = 0
  · simp [v,Real.circleAverage_const]
  rw [ite_eq_right v,Shifts.mode_zero (Nat.pos_of_ne_zero v)]

public theorem integral_total (j l q : ℕ) :
    HasSum (fun k ↦ ∫ θ in angles, kernel j l q k θ)
      ((2*π:ℝ) • (if l=j ∧ q=0 then (1:ℂ) else 0)) := by
  have t := kernel_integrals j l q
  by_cases h : l=j
  · simpa only [ite_true,h,true_and,mode,eq_self_iff_true] using t
  simpa only [ite_eq_right h,integral_zero,h,false_and,smul_zero,ite_false] using t
end Hardy
end
end MandelbrotArea.Faber
