module

public import MandelbrotArea.TraceWeakApprox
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

/-!
# Weak limits and a uniform upper bound on open sets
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
namespace Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public abbrev Space := FiniteMeasure (ℂ × ℂ)

@[expose] public def model (n : ℕ) : Space :=
  ⟨approx n,⟨(approx_bound n).trans_lt (by finiteness)⟩⟩

public lemma model_eq (n : ℕ) : (model n : Measure (ℂ × ℂ)) = approx n := rfl

public lemma model_member (n : ℕ) :
    (model n).mass ≤ 32*NNReal.pi^2 ∧ model n boxᶜ = 0 := by
  constructor
  · rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,model_eq]
    push_cast
    exact approx_bound n
  · rw [← ENNReal.coe_eq_zero,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,model_eq,beyond]

public theorem compact_limit :
    ∃ μ : Space, μ.mass ≤ 32*NNReal.pi^2 ∧ μ boxᶜ = 0 ∧
      ∃ L : Filter ℕ, L.NeBot ∧ L ≤ atTop ∧ Tendsto model L (𝓝 μ) := by
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have v := isCompact_setOfPred_finiteMeasure_le_of_isCompact (32*NNReal.pi^2) compact_box
  obtain ⟨μ,⟨a,b⟩,w⟩ := v.ultrafilter_le_nhds (L.map model)
    (le_principal_iff.mpr (show ∀ᶠ i in (L : Filter ℕ), _ from
      Eventually.of_forall model_member))
  exact ⟨μ,a,b,L,inferInstance,Ultrafilter.of_le _,w⟩

/-- Portmanteau for a uniform upper bound on an open set, allowing
the masses of the approximations to vary. -/
public theorem open_bound {μ : Space} {v : ℕ → Space} {B : ℝ≥0∞}
    {L : Filter ℕ} [L.NeBot] (u : IsOpen K) (t : Tendsto v L (𝓝 μ))
    (w : ∀ᶠ i in L, (v i : Measure (ℂ × ℂ)) K ≤ B) :
    (μ : Measure (ℂ × ℂ)) K ≤ B := by
  have H : Tendsto (fun i ↦ (v i : Measure (ℂ × ℂ)) univ) L
      (𝓝 ((μ : Measure (ℂ × ℂ)) univ)) := by
    simp_rw [← FiniteMeasure.ennreal_mass]
    exact (ENNReal.continuous_coe.comp FiniteMeasure.continuous_mass).continuousAt.tendsto.comp t
  have G := ENNReal.Tendsto.sub H (tendsto_const_nhds (x:=B)) (Or.inl (by finiteness))
  have D : ∀ᶠ i in L, (v i : Measure (ℂ × ℂ)) univ - B ≤
      (v i : Measure (ℂ × ℂ)) Kᶜ := by
    filter_upwards [w] with i hi
    rw [measure_compl u.measurableSet (by finiteness)]
    exact tsub_le_tsub_left hi _
  have U := (limsup_le_limsup D).trans (FiniteMeasure.limsup_measure_closed_le_of_tendsto
    t u.isClosed_compl)
  rw [G.limsup_eq,tsub_le_iff_right,add_comm] at U
  exact (ENNReal.add_le_add_iff_right (by finiteness :
    (μ : Measure (ℂ × ℂ)) Kᶜ ≠ ∞)).mp
      ((measure_add_measure_compl u.measurableSet).le.trans U)
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
