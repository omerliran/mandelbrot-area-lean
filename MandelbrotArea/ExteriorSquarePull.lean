module

public import MandelbrotArea.ExteriorSquareTest
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Piecewise
import Ray.Hartogs.Hartogs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average

/-!
# Almost-everywhere induction over finite escapes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace AccessPlane
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor Seam Bornology
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {u : Z} {A : Z → ℂ → ℂ}
variable {ρ : ℂ → ℂ} {B₀ : (ℂ × ℂ) × ℂ → ℂ}
variable {Δ : ℂ × ℂ → ℂ → ℂ}
variable {B₁ C₁ : Set ℂ}
variable {Φ Ψ : ℂ ≃ₜ ℂ} {t : ℂ × ℂ}
open MomentDbar Normalize
variable {A₀ : ℂ ≃ₜ ℂ}

variable {J₀ L₀ : ℂ × ℂ → ℂ → ℂ} {q : ℂ × ℂ}

variable {D₀ : ℂ →L[ℝ] ℂ} {β : ℂ → ℝ} {v : ℂ}

variable {H₁ H₂ Y₀ : ℂ ≃ₜ ℂ} {S₁ S₂ U₁ U₂ V₁ V₂ : Set ℂ}

/-- Transfer a null exceptional set by local analytic inverses,
outside the one critical point. -/
public theorem back_ae (q : QuadraticLike f U V) {P : ℂ → Prop}
    (a : ∀ᵐ z ∂volume, P z) : ∀ᵐ z ∂volume, z ∈ U → P (f z) := by
  let E := {z | z ∈ U ∧ z ≠ 0 ∧ ¬P (f z)}
  have h (x) (m : x ∈ E) : ∃ D ∈ 𝓝 x, volume (D ∩ E) = 0 := by
    have n := Trail.regular q m.1 m.2.1
    have b := q.analytic x m.1
    let g := b.hasStrictDerivAt.localInverse _ _ _ n
    have l : AnalyticAt ℂ g (f x) := b.analyticAt_localInverse n
    let T := {z | ¬ P z ∧ AnalyticAt ℂ g z}
    let D := {z | g (f z) = z ∧ AnalyticAt ℂ g (f z)}
    have v : volume T = 0 := measure_mono_null (fun _ j ↦ j.1) (ae_iff.mp a)
    have w : DifferentiableOn ℝ g T :=
      fun _ i ↦ (i.2.differentiableAt.restrictScalars ℝ).differentiableWithinAt
    refine ⟨D,inter_mem (b.hasStrictDerivAt.eventually_left_inverse n)
      (b.continuousAt.eventually l.eventually_analyticAt),?_⟩
    apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume w v)
    intro z i
    exact ⟨f z,⟨i.2.2.2,i.1.2⟩,i.1.1⟩
  choose! D j t using h
  obtain ⟨A,c,s,k⟩ := IsLindelof.of_coe.elim_nhds_subcover D j
  have l : volume E = 0 := by
    refine measure_mono_null (t:=⋃ x ∈ A, D x ∩ E) ?_
      ((measure_biUnion_null_iff c).mpr fun _ i ↦ t _ (s _ i))
    intro x i
    obtain ⟨z,e⟩ := mem_iUnion.mp (k i)
    obtain ⟨m,v⟩ := mem_iUnion.mp e
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨m,v,i⟩⟩
  have y : ∀ᵐ x ∂volume, x ∉ E := ae_iff.mpr (by simp [l])
  have o : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [y,o] with x b m i
  exact by_contra fun n ↦ b ⟨i,m,n⟩

/-- Pull an almost-everywhere assertion inwards from the exterior.
All finite first exit levels and the nonescaping set are accounted for. -/
public theorem through (q : QuadraticLike f U V) (d : Frame f U S Φ) {P : ℂ → Prop}
    (a : ∀ᵐ z ∂volume, z ∉ S → P z)
    (b : ∀ᵐ z ∂volume, z ∈ S → P (f z) → P z)
    (c : ∀ᵐ z ∂volume, z ∈ filled f U → P z) :
    ∀ᵐ z ∂volume, P z := by
  have h (n : ℕ) : ∀ᵐ z ∂volume, f^[n] z ∉ S → P z := by
    induction n with
    | zero => exact a
    | succ n ih =>
      filter_upwards [a,b,back_ae q ih] with z o i r m
      by_cases l : z ∈ S
      · exact i l (r (d.compact (subset_closure l)) m)
      exact o l
  filter_upwards [ae_all_iff.mpr h,c] with z e i
  by_contra j
  apply j
  apply i
  intro n
  exact d.compact (subset_closure (not_not.mp (mt (e n) j)))

end AccessPlane
end
end MandelbrotArea.Periods.Parapuzzle
