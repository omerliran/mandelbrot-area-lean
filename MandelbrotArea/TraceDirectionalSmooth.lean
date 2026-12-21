module

public import MandelbrotArea.TraceDirectionalWedge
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

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Agreement with the smooth Hessian integral at finite depth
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
namespace Directional
open Weak Green
variable {μ τ : Space} {φ ψ : P → ℝ} {e a p : P}
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {V : Family} {h : P → ℝ}

@[expose] public def slice (τ : Space) (h ψ : P → ℝ) :=
  ∫ p, h p * ψ p ∂(τ : Measure P)

@[expose] public def action (V : Family) (h ψ : P → ℝ) :=
  (slice (V coord unit_coord) h (mix diag twist coord coord ψ) +
    slice (V fiber unit_fiber) h (mix diag twist fiber fiber ψ) -
    (slice (V diag unit_diag) h (mix diag 0 coord fiber ψ) +
     slice (V twist unit_twist) h (mix twist 0 coord fiber ψ))) / π^2

@[expose] public def fields (n : ℕ) : Family := fun _ u ↦ component u n

@[expose] public def piece (n : ℕ) (e : P) (h ψ : P → ℝ) (p : P) :=
  portion e n p * (h p * ψ p)

public lemma piece_apply (u : ‖e‖ ≤ 1) (n : ℕ) (h ψ : P → ℝ) :
    slice (fields n e u) h ψ = ∫ p in box, piece n e h ψ p := by
  change (∫ p in box, h p * ψ p ∂(volume : Measure P).withDensity
    (fun x ↦ ENNReal.ofReal (portion e n x))) = _
  rw [← integral_indicator compact_box.measurableSet,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_portion e n).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator compact_box.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  by_cases b : p ∈ box
  · simp [b,ENNReal.toReal_ofReal (positive e n p),piece]
  simp [b]

public lemma piece_int (v : Continuous h) (g : ContDiff ℝ 2 ψ) (n : ℕ)
    (e a b k d : P) : IntegrableOn (piece n e h (mix a b k d ψ)) box :=
  ((continuous_portion e n).mul (v.mul (mix_cont g ..))).continuousOn.integrableOn_compact
    compact_box

public theorem smooth_action (v : Continuous h) (g : ContDiff ℝ 2 ψ) (n : ℕ) :
    action (fields n) h ψ = ∫ p in box, h p * wedge (approxGreen n) ψ p := by
  have A := piece_int v g n coord diag twist coord coord
  have B := piece_int v g n fiber diag twist fiber fiber
  have C := piece_int v g n diag diag 0 coord fiber
  have D := piece_int v g n twist twist 0 coord fiber
  unfold action
  simp_rw [piece_apply]
  erw [← integral_add A B,← integral_add C D,← integral_sub (A.add B) (C.add D),
    ← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  simp only [Pi.add_apply,piece,portion,polarized]
  ring
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
