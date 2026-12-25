module

public import MandelbrotArea.ExteriorSquareRay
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
# Fixed-label equations and hybrid comparison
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

/-- The equations are indexed by a fixed domain. No derivatives
of the dependence of the global charts on the parameter occur. -/
public structure Fits (f g : ℂ → ℂ) (S : Set ℂ) (Φ Ψ Y : ℂ ≃ₜ ℂ) : Prop where
  out : ∀ z ∉ S, Y z = Ψ.symm (Φ z)
  inside : ∀ z ∈ S, Y (f z) = g (Y z)

public lemma carries (d : Frame f U S Φ) (e : Frame g V T Ψ)
    (o : ∀ z ∉ S, Y₀ z = Ψ.symm (Φ z)) (x : ℂ) :
    Y₀ x ∈ T ↔ x ∈ S := by
  constructor
  · intro j
    by_contra u
    rw [o _ u] at j
    exact unround e (outside d u) j
  intro j
  by_contra u
  have r := unround d (outside e u)
  have b : Y₀ (Φ.symm (Ψ (Y₀ x))) = Y₀ x := by
    rw [o _ r,Φ.apply_symm_apply,Ψ.symm_apply_apply]
  exact r ((Y₀.injective b).symm ▸ j)

public lemma Fits.reverse (d : Frame f U S Φ) (e : Frame g V T Ψ)
    (h : Fits f g S Φ Ψ Y₀) : Fits g f T Ψ Φ Y₀.symm := by
  have a (z) : Y₀.symm z ∈ S ↔ z ∈ T := by
    rw [← carries d e h.out,Y₀.apply_symm_apply]
  constructor
  · intro z i
    apply Y₀.injective
    rw [Y₀.apply_symm_apply,h.out _ (unround d (outside e i)),Φ.apply_symm_apply,
      Ψ.symm_apply_apply]
  intro z i
  apply Y₀.injective
  rw [Y₀.apply_symm_apply,h.inside _ ((a z).mpr i),Y₀.apply_symm_apply]

public lemma Fits.maps (d : Frame f U S Φ) (e : Frame g V T Ψ)
    (h : Fits f g S Φ Ψ Y₀) : MapsTo Y₀ (filled f U) (filled g V) := by
  intro x m n
  have u (i) := d.contains (Renorm.Envelope.repeat_filled m i)
  have y (i : ℕ) : g^[i] (Y₀ x) = Y₀ (f^[i] x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',ih,h.inside _ (u i)]
  rw [y]
  exact e.compact (subset_closure ((carries d e h.out _).mpr (u n)))

public lemma Fits.image (d : Frame f U S Φ) (e : Frame g V T Ψ)
    (h : Fits f g S Φ Ψ Y₀) : Y₀ '' filled f U = filled g V :=
  Subset.antisymm (h.maps d e).image_subset (fun z m ↦
    ⟨_,(h.reverse d e).maps e d m,Y₀.apply_symm_apply z⟩)

public theorem Fits.equal (q : QuadraticLike f U U₁) (d : Frame f U S Φ) (e : Frame g V T Ψ)
    (m : Model f U S Φ H₁ a) (n : Model g V T Ψ H₂ b) (v : a ∈ M)
    (h : Fits f g S Φ Ψ Y₀) (l : PrincipalOn Y₀ (filled f U)) : a = b := by
  have r : Y₀ 0 = 0 := by
    apply H₂.injective
    rw [n.chart.zero]
    apply pin (Φ:=Y₀.trans H₂) (c:=b) q
    filter_upwards [d.open_disk.eventually_mem d.critical] with z i
    have j := (carries d e h.out _).mpr i
    change H₂ (Y₀ (f z)) = quad b (H₂ (Y₀ z))
    rw [h.inside _ i,← n.relation]
    simp [plane,j]
  have a₀ := h.maps d e (m.chart.critical.mp v)
  rw [r] at a₀
  have v₀ := n.chart.critical.mpr a₀
  exact Rim.Bridge.compare_charts v v₀ (m.chart.chart v) (n.chart.chart v₀)
    (Rim.Bridge.direct l.1 l.displacement l.conformal) (h.image d e)
    d.open_disk d.contains h.inside

public theorem equal_fits (d : Frame f U S Φ) (e : Frame g V T Ψ)
    (h : Model f U S Φ H₁ a) (k : Model g V T Ψ H₂ a)
    (u : ∀ᶠ z in cocompact ℂ, Φ z = z) (v : ∀ᶠ z in cocompact ℂ, Ψ z = z) :
    Fits f g S Φ Ψ (H₁.trans H₂.symm) := by
  let Y₀ := H₁.trans H₂.symm
  have r : ∀ z ∉ S, Y₀ z = Ψ.symm (Φ z) := fun _ i ↦ agrees d e h k u v i
  refine ⟨r,?_⟩
  intro z i
  have j := (carries d e r _).mpr i
  have t := k.relation (Y₀ z)
  have s := h.relation z
  simp only [plane,piecewise,i,j,ite_true] at s t
  apply H₂.injective
  change H₂ (H₂.symm (H₁ (f z))) = H₂ (g (Y₀ z))
  rw [H₂.apply_symm_apply,s,t,show H₂ (Y₀ z) = H₁ z from H₂.apply_symm_apply _]

end AccessPlane
end
end MandelbrotArea.Periods.Parapuzzle
