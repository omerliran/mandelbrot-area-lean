module

public import MandelbrotArea.TraceSlopeBelow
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
# Global bound for every positive common minorant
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

@[expose] public def priceLimit (ε : ℝ) :=
  ENNReal.ofReal (2*ε^2) * ((NNReal.pi:ℝ≥0∞) * volume (ball (0:ℂ) 3))

public lemma common_bound (u : 0 < h) (l : depth h ≤ n) (ε : ℝ) :
    common n h ε Wide.domain ≤ priceLimit ε + small h := by
  rw [common,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply'
    Wide.domain_open.measurableSet,inter_self,withDensity_apply _ Wide.domain_open.measurableSet]
  refine add_le_add (mul_le_mul_right ?_ _) (total_bound u l)
  refine le_trans (measure_mono (show Wide.domain ⊆ ball (0:ℂ) 3 ×ˢ (univ : Set ℂ)
    from fun _ y ↦ ⟨y,mem_univ _⟩)) ?_
  exact fiber_total n measurableSet_ball

public lemma global_bound [IsFiniteMeasure ν] (H : System μ V)
    (r : ∀ w, ν ≤ limitMeasure V (1,w)) (u : 0 < h) (e : 0 < ε) :
    ν (Wide.domain ∩ Gate h) ≤ priceLimit ε + small h := by
  obtain ⟨L,l,d,_,W⟩ := H.joint
  have y := Ultrafilter.of_le L
  let J := Ultrafilter.of L
  let F := fun n ↦ common n h ε
  have a (w : ℂ) : lower J F ν (patch h w ε) :=
    below (y.trans d) (fun z v ↦ (W z v).mono_left y) (r w) h ε
  refine (glue (fun w ↦ patch_open h w ε) a _ (covered h e)
    (Wide.domain_open.inter (gate_open h))).trans ?_
  refine (increasing J F inter_subset_left).trans ?_
  refine le_of_tendsto (content_limit J F Wide.domain) ?_
  filter_upwards [(eventually_ge_atTop (depth h)).filter_mono (y.trans d)] with n g
  exact common_bound u g ε
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
