module

public import MandelbrotArea.HybridUniqueRigid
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
# Independence of the principal chart on connected filled sets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
namespace Bridge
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
variable {h₁ h₂ : ℂ ≃ₜ ℂ}

public lemma chart_change (s : Chart f S a H) : Change H S :=
  direct s.principal.1 s.principal.displacement s.principal.conformal

public lemma chart_back (s : Chart f S a H) : Change H.symm (body a) :=
  reverse s.principal.1 s.principal.displacement s.principal.conformal s.image

public lemma identical (S : Set ℂ) : Change (Homeomorph.refl ℂ) S := by
  refine ⟨⟨0,fun z ↦ by simp⟩,fun L p ↦ ⟨L,p,fun _ _ _ i ↦ i⟩,
    fun _ m ↦ m,Eventually.of_forall ?_⟩
  exact fun _ _ ↦ differentiableAt_id

/-- Compare different maps when a local change of coordinates carries the
specified filled sets and the dynamics near them. -/
public theorem compare_charts (h : a ∈ M) (l : b ∈ M)
    (s : Chart f S a h₁) (t : Chart g T b h₂)
    (k : Change H S) (p : H '' S = T) (o : IsOpen U) (r : S ⊆ U)
    (q : ∀ z ∈ U, H (f z) = g (H z)) : a = b := by
  have u (x) : h₁.symm x ∈ S ↔ x ∈ body a := by rw [← s.member,h₁.apply_symm_apply]
  have v (x) : H x ∈ T ↔ x ∈ S := by rw [← p,H.injective.mem_set_image]
  let J := (h₁.symm.trans H).trans h₂
  have j : Change J (body a) := ((chart_back s).trans k (fun x ↦ (u x).mpr)).trans
    (chart_change t) (fun x z ↦ (v _).mpr ((u x).mpr z))
  obtain ⟨D,d,y,e⟩ := s.near
  obtain ⟨L,o₁,n,w⟩ := t.near
  let V := D ∩ U ∩ H ⁻¹' L
  have b₀ : IsOpen V := (d.inter o).inter (o₁.preimage H.continuous)
  apply j.same h l _ (h₂.isOpenMap _ (H.isOpenMap _ b₀))
  · rw [← t.image,← p]
    exact image_mono (image_mono fun x m ↦ ⟨⟨y m,r m⟩,n ((v x).mpr m)⟩)
  · rintro _ ⟨_,⟨x,⟨⟨m,b₁⟩,c⟩,rfl⟩,rfl⟩
    change h₁ (H.symm (h₂.symm (quad b (h₂ (H x))))) =
      quad a (h₁ (H.symm (h₂.symm (h₂ (H x)))))
    rw [← w _ c,← q _ b₁,h₂.symm_apply_apply,h₂.symm_apply_apply,
      H.symm_apply_apply,H.symm_apply_apply,e _ m]
  intro z
  exact (t.member _).trans ((v _).trans (u z))

/-- Independence of the principal construction at a connected member. -/
public theorem unique (h : a ∈ M) (l : b ∈ M)
    (s : Chart f S a h₁) (t : Chart f S b h₂) : a = b :=
  compare_charts h l s t (identical S) (by simp) isOpen_univ (subset_univ _)
    (fun _ _ ↦ rfl)

public theorem straight (s : Straight n U V c a) (t : Straight n U V c b) : a = b := by
  obtain ⟨_,p⟩ := s.chart
  obtain ⟨_,q⟩ := t.chart
  exact unique s.target t.target p q

/-- On an ordinary quadratic the label is the parameter itself. -/
public theorem ordinary (h : a ∈ M) (l : b ∈ M) (s : Chart (quad a) (body a) b H) :
    a = b := by
  obtain ⟨D,d,y,e⟩ := s.near
  apply (chart_change s).same h l s.member (H.isOpenMap D d)
  · rw [← s.image];exact image_mono y
  rintro _ ⟨x,m,rfl⟩
  rw [← e _ m,H.symm_apply_apply,H.symm_apply_apply]

end Bridge
end Rim
end
end MandelbrotArea.Periods.Parapuzzle
