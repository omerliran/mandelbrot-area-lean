module

public import MandelbrotArea.TraceSlopePatch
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
# A common positive measure controlling each locally chosen direction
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

public lemma at_patch (l : 2*depth h ≤ n) (v : p ∈ patch h w ε) :
    ENNReal.ofReal (portion (1,w) n p) ≤
      ENNReal.ofReal (2*ε^2) * ENNReal.ofReal (portion (0,1) n p) + totalDebt n h p := by
  obtain ⟨c,z⟩ := p
  by_cases b : ‖(quad c)^[n] z‖ ≤ 1
  · have d : ‖c‖ ≤ 3 := (mem_ball_zero_iff.mp v.1).le
    obtain ⟨i,a,g⟩ := mem_iUnion.mp (v.2.resolve_left (fun f ↦ f (confined d l b)))
    have J : debt n h i (c,z) ≤ totalDebt n h (c,z) :=
      Finset.single_le_sum (f:=fun i ↦ debt n h i (c,z)) (fun _ _ ↦ bot_le)
        (Finset.mem_univ i)
    rw [debt,indicator_of_mem
      (show (c,z) ∈ {p : P | p.2 ∈ Compare.piece p.1 n h i} from ⟨b,a⟩)] at J
    exact (horizontal ((shorter h i).trans (by omega)) b g).trans (add_le_add le_rfl J)
  have M : Weak.weight (poly n (c,z)) = 0 := by
    rw [Weak.weight,max_eq_left]
    change 1 - ‖(quad c)^[n] z‖^2 ≤ 0
    exact sub_nonpos.mpr (one_le_pow₀ (not_le.mp b).le)
  simp [portion_eq,M]

@[expose] public def common (n h : ℕ) (ε : ℝ) : Measure P :=
  ENNReal.ofReal (2*ε^2) • Directional.sequence (0,1) n +
    (volume.withDensity (totalDebt n h)).restrict Wide.domain

public lemma compare_patch (l : 2*depth h ≤ n) (b : MeasurableSet K) (v : K ⊆ patch h w ε) :
    Directional.sequence (1,w) n K ≤ common n h ε K := by
  rw [common,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply b,
    withDensity_apply _ (b.inter Wide.domain_open.measurableSet),sequence_apply _ _ b,
    sequence_apply _ _ b]
  have D := setLIntegral_mono' (μ:=volume) (b.inter compact_box.measurableSet)
    (fun _ u ↦ at_patch l (v u.1))
  have A := (continuous_portion (0,1) n).measurable.ennreal_ofReal
  have A' : Measurable (fun p : P ↦ ENNReal.ofReal (2*ε^2) *
      ENNReal.ofReal (portion (0,1) n p)) := measurable_const.mul A
  rw [lintegral_add_left A',lintegral_const_mul _ A] at D
  exact D.trans (add_le_add le_rfl (lintegral_mono_set (fun _ y ↦ ⟨y.1,(v y.1).1⟩)))
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
