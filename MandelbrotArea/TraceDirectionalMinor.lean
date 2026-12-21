module

public import MandelbrotArea.TraceGreenLimit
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

/-!
# Weak compactness below a fixed trace measure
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

/-- Any sequence of positive measures dominated term by term by
the polynomial model is compact along the same ultrafilter. -/
public lemma minor_compact (v : ℕ → Space)
    (D : ∀ n, (v n : Measure P) ≤ (model n : Measure P)) (U : Ultrafilter ℕ) :
    ∃ τ : Space, Tendsto v (U : Filter ℕ) (𝓝 τ) := by
  have H (n : ℕ) : (v n).mass ≤ 32*NNReal.pi^2 ∧ v n boxᶜ = 0 := by
    obtain ⟨a,b⟩ := model_member n
    constructor
    · apply le_trans _ a
      rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
      exact D n _
    apply nonpos_iff_eq_zero.mp
    rw [← b,← ENNReal.coe_le_coe,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact D n _
  obtain ⟨τ,_,a⟩ := (isCompact_setOfPred_finiteMeasure_le_of_isCompact
    (32*NNReal.pi^2) compact_box).ultrafilter_le_nhds (U.map v)
      (le_principal_iff.mpr (show ∀ᶠ i in (U : Filter ℕ), _ from Eventually.of_forall H))
  exact ⟨τ,a⟩

public theorem minor_limit {U : Ultrafilter ℕ}
    (w : Tendsto model (U : Filter ℕ) (𝓝 μ)) (v : ℕ → Space)
    (D : ∀ n, (v n : Measure P) ≤ (model n : Measure P)) :
    ∃ τ : Space, (τ : Measure P) ≤ (μ : Measure P) ∧
      Tendsto v (U : Filter ℕ) (𝓝 τ) := by
  let r (n : ℕ) : Space := ⟨(model n : Measure P) - (v n : Measure P),
    ⟨lt_of_le_of_lt (Measure.sub_le _) (measure_lt_top _ _)⟩⟩
  obtain ⟨τ,a⟩ := minor_compact v D U
  obtain ⟨σ,b⟩ := minor_compact r (fun _ ↦ Measure.sub_le) U
  have K (n : ℕ) : model n = v n + r n := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add]
    ext s hs
    rw [Measure.add_apply]
    change _ = _ + ((model n : Measure P) - (v n : Measure P)) s
    rw [Measure.sub_apply hs (D n),add_tsub_cancel_of_le (D n s)]
  refine ⟨τ,?_,a⟩
  have E : μ = τ + σ := tendsto_nhds_unique_of_eventuallyEq
    w (a.add b) (Eventually.of_forall K)
  rw [E,FiniteMeasure.toMeasure_add]
  intro s
  rw [Measure.add_apply]
  exact le_add_of_nonneg_right bot_le
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
