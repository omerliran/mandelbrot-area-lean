module

public import MandelbrotArea.SeamLiftPrepare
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
# Transport of the precise exterior marking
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
variable {B₁ C₁ : Set ℂ}
variable {Φ Ψ : ℂ ≃ₜ ℂ} {t : ℂ × ℂ}

/-- Data of a single gluing disk. In this exterior coordinate the
return agrees with the square at the seam. -/
public structure Frame (f : ℂ → ℂ) (U S : Set ℂ) (Φ : ℂ ≃ₜ ℂ) : Prop where
  open_disk : IsOpen S
  compact : closure S ⊆ U
  critical : (0:ℂ) ∈ S
  contains : filled f U ⊆ S
  round : Φ '' S = ball 0 2
  match_edge : ∀ z ∈ frontier S, Φ (f z) = (Φ z)^2

public lemma Frame.edge (h : Frame f U S Φ) (i : x ∈ frontier S) : ‖Φ (f x)‖ = 4 := by
  have a : Φ x ∈ Φ '' frontier S := ⟨_,i,rfl⟩
  rw [Φ.image_frontier,h.round,frontier_ball _ (by norm_num),mem_sphere_zero_iff_norm] at a
  rw [h.match_edge _ i,norm_pow,a]
  norm_num

public lemma Frame.exits (h : Frame f U S Φ)
    (j : ∀ z ∈ closure U, ‖Φ z‖ < 4) (x) (i : x ∈ frontier S) :
    f x ∉ closure U := fun k ↦ (j _ k).ne (h.edge i)

/-- Transporting the exterior coordinate by the inverse motion gives
the correct marking also at disconnected nearby members. -/
public lemma Frame.transport (d : Region P D W T)
    (h : Frame (P p) (W ∩ P p ⁻¹' T) S Φ)
    (j : ∀ z ∈ closure (W ∩ P p ⁻¹' T), ‖Φ z‖ < 4)
    (m : Move P p W T S Δ t) (A : ℂ ≃ₜ ℂ) (e : ∀ z, A z = z + Δ t z) :
    Frame (P t) (W ∩ P t ⁻¹' T) (A '' S) (A.symm.trans Φ) := by
  obtain ⟨a,b,c,_⟩ := m.image A e
  refine ⟨A.isOpenMap _ h.open_disk,b,⟨_,h.critical,a⟩,by rw [d.filled_eq];exact c,?_,?_⟩
  · rw [image_image]
    simpa only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using h.round
  rw [← A.image_frontier]
  rintro _ ⟨z,i,rfl⟩
  have z₀ : A (P p z) = P p z := by
    rw [e,m.support _ (fun k ↦ h.exits j _ i (subset_closure k)),add_zero]
  have b₀ : P t (A z) = P p z := by rw [e,m.boundary _ i]
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,A.symm_apply_apply,b₀,
    show A.symm (P p z) = P p z from A.injective (by rw [A.apply_symm_apply,z₀])]
  exact h.match_edge _ i

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
