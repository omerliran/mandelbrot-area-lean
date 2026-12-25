module

public import MandelbrotArea.SeamLiftMove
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
/-!
# An analytic family of uniformly small seam adjustments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Seam
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor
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

/-- Uniform smallness in C¹ over the whole dynamical plane. The second
derivatives need only exist continuously for the gluing argument. -/
public theorem Adjustment.uniform (d : Adjustment P p S U Δ) (k : IsCompact (closure W))
    (s : U ⊆ W) (e : 0 < ε) :
    ∀ᶠ t in 𝓝 p, ContDiff ℝ 2 (Δ t) ∧ ∀ z,
      Jet Δ t z ∧ ‖Δ t z‖ < ε ∧ ‖fderiv ℝ (Δ t) z‖ < ε := by
  have h : ∀ᶠ t in 𝓝 p, ∀ z ∈ closure W, Jet Δ t z ∧
      ‖Δ t z‖ < ε ∧ ‖fderiv ℝ (Δ t) z‖ < ε :=
    DiskIndex.tube k (fun z _ ↦ small (d.jet z) d.base e)
  filter_upwards [h] with t u
  have m (z) : Jet Δ t z ∧ ‖Δ t z‖ < ε ∧ ‖fderiv ℝ (Δ t) z‖ < ε := by
    by_cases j : z ∈ closure W
    · exact u z j
    have i := d.away z (fun h ↦ j (subset_closure (s h)))
    obtain ⟨a,b⟩ := zero (p:=t) i
    exact ⟨a,by rw [i.self_of_nhds t,norm_zero];exact e,by rw [b,norm_zero];exact e⟩
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z ↦ ?_),m⟩
  exact (m z).1.1.comp (f:=fun x ↦ (t,x)) z (contDiffAt_const.prodMk contDiffAt_id)

/-- The matching equality holds on one neighborhood of the entire
seam, uniformly for all sufficiently near parameters. -/
public theorem Adjustment.seam (d : Adjustment P p S U Δ) (k : IsCompact S) :
    ∀ᶠ t in 𝓝 p, ∀ z ∈ S, ∀ᶠ y : (ℂ × ℂ) × ℂ in 𝓝 (t,z),
      P y.1 (y.2 + Δ y.1 y.2) = P p y.2 :=
  DiskIndex.tube k fun z i ↦ eventually_eventually_nhds.mpr (d.match_near z i)

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
