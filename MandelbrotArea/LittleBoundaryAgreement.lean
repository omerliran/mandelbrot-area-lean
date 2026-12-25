module

public import MandelbrotArea.LittleBoundaryRigidity
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Agreement on a transported return and rigidity of the parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

open MomentDbar

/-- Data retained from a principal straightening. The set argument is
the filled set, and the conjugacy equation is on a neighborhood of it. -/
public structure Chart (f : ℂ → ℂ) (S : Set ℂ) (w : ℂ) (h : ℂ ≃ₜ ℂ) : Prop where
  principal : PrincipalOn h S
  image : h '' S = body w
  conformal : DifferentiableOn ℂ h (interior S)
  near : ∃ D : Set ℂ, IsOpen D ∧ S ⊆ D ∧ ∀ z ∈ D, h (f z) = quad w (h z)

variable {h₁ h₂ : ℂ ≃ₜ ℂ}

public lemma Chart.member (s : Chart f S w h₁) (z : ℂ) :
    h₁ z ∈ body w ↔ z ∈ S := by
  rw [← s.image,h₁.injective.mem_set_image]

public lemma Chart.boundary (s : Chart f S w h₁) (u : interior S = ∅) :
    ∀ z ∈ S, h₁ z ∈ frontier (body w) := by
  have i : interior (body w) = ∅ := by rw [← s.image,← h₁.image_interior,u,image_empty]
  intro z b
  rw [frontier,i,sdiff_empty]
  exact subset_closure ((s.member _).mpr b)

@[expose] public def compare (h₁ H h₂ : ℂ ≃ₜ ℂ) (z : ℂ) := h₂ (H (h₁.symm z))

public lemma Chart.outside (s : Chart f S w h₁) (t : Chart g T w h₂)
    (e : H '' S = T) : MapsTo (compare h₁ H h₂) (body w)ᶜ (body w)ᶜ := by
  intro z v j
  change h₂ (H (h₁.symm z)) ∈ body w at j
  have k := (t.member _).mp j
  rw [← e,H.injective.mem_set_image] at k
  apply v
  simpa using (s.member _).mpr k

public lemma Chart.equation (s : Chart f S w h₁) (t : Chart g T w h₂)
    (e : H '' S = T) (q : Semiconj H f g) :
    ∃ U : Set ℂ, IsOpen U ∧ body w ⊆ U ∧ ∀ z ∈ U,
      compare h₁ H h₂ (quad w z) = quad w (compare h₁ H h₂ z) := by
  obtain ⟨A,a,l,u⟩ := s.near
  obtain ⟨C,b,k,v⟩ := t.near
  refine ⟨h₁ '' (A ∩ H ⁻¹' C),h₁.isOpenMap _ (a.inter (b.preimage H.continuous)),?_,?_⟩
  · rw [← s.image]
    exact image_mono fun x j ↦ ⟨l j,k (e ▸ mem_image_of_mem H j)⟩
  rintro _ ⟨x,⟨i,j⟩,rfl⟩
  rw [compare,compare,← u x i,h₁.symm_apply_apply,h₁.symm_apply_apply,q x,v _ j]

public lemma Chart.displacement (s : Chart f S w h₁) (t : Chart g T w h₂)
    (j : ∀ z, ‖H z - z‖ ≤ B) :
    ∃ C : ℝ, ∀ z, ‖compare h₁ H h₂ z - z‖ ≤ C := by
  obtain ⟨A,a⟩ := s.principal.displacement
  obtain ⟨D,d⟩ := t.principal.displacement
  refine ⟨D+(B+A),fun z ↦ ?_⟩
  have e := a (h₁.symm z)
  rw [h₁.apply_symm_apply,norm_sub_rev] at e
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (d (H (h₁.symm z)))
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (j _) e)))

public theorem agreement (h : w ∈ M) (s : Chart f S w h₁) (t : Chart g T w h₂)
    (u : interior S = ∅) (e : H '' S = T) (q : Semiconj H f g)
    (b : ∀ z, ‖H z - z‖ ≤ B) :
    ∀ z ∈ S, h₂ (H z) = h₁ z := by
  obtain ⟨A,d⟩ := s.displacement t b
  obtain ⟨U,o,k,l⟩ := s.equation t e q
  have c : Continuous (compare h₁ H h₂) :=
    h₂.continuous.comp (H.continuous.comp h₁.symm.continuous)
  intro z i
  simpa only [compare,h₁.symm_apply_apply] using
    fixes_frontier h c (s.outside t e) d o k l _ (s.boundary u z i)

/-- With an isolated quadratic-like return and all cycles repelling,
a transported return cannot have the same principal straightening at
two distinct parameters. -/
public theorem same_parameter (h : w ∈ M) (p : 0 < n) (r : Repelling a)
    (s : QuadraticLike ((quad a)^[n]) U V) (j : (0:ℂ) ∈ filled ((quad a)^[n]) U)
    (k : Chart ((quad a)^[n]) (filled ((quad a)^[n]) U) w h₁)
    (l : Chart ((quad b)^[n]) T w h₂)
    (m : Joined H) (d : ∀ z, ‖H z - z‖ ≤ B) (q : Semiconj H (quad a) (quad b))
    (v : ∀ z ∉ body a, DifferentiableAt ℂ H z) (e : H '' filled ((quad a)^[n]) U = T) :
    a = b := by
  have u := Capture.parameter s j p
  have o := interior_mono (little_subset p u s)
  rw [Recurrence.Fatou.empty_interior u r,subset_empty_iff] at o
  exact captured_rigidity s j p r m d q v l.principal.1
    (mapsTo_iff_image_subset.mpr e.subset) (agreement h k l o e (q.iterate_right n) d)
    k.principal.conformal l.principal.conformal

end Rim
end
end MandelbrotArea.Periods.Parapuzzle
