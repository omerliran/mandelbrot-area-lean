module

public import MandelbrotArea.CenterDiskExtend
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
# A center between connected and escaping members
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Trail
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {J L : ℂ → Set ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
variable {u : ℂ → ℂ} {W : Set ℂ}

public lemma Transfer.keeps (t : Transfer f g U V u)
    (l : QuadraticLike g V W) (k : Principal g V b G₀) (e : b ∉ M)
    (p : IsPreconnected S) (j : S ⊆ cluster f U) : InjOn f S := by
  have d : ContinuousOn (G₀ ∘ u) S :=
    G₀.continuous.comp_continuousOn (t.cont.mono j)
  have v : (G₀ ∘ u) '' S ⊆ boundedSet b := by
    rw [← k.image,image_comp]
    exact image_mono (image_subset_iff.mpr (t.maps.mono_left j))
  have c : IsCompact (boundedSet b) := k.image ▸ l.compact.image G₀.continuous
  have w := separated c e (p.image _ d) v
  obtain ⟨D,_,i,_,r⟩ := k.near
  intro x m y a₀ q
  have h := j m
  have h₀ := j a₀
  apply t.inj h h₀
  apply G₀.injective
  apply w (mem_image_of_mem (G₀ ∘ u) m) (mem_image_of_mem (G₀ ∘ u) a₀)
  rw [comp_apply,comp_apply,← r _ (i (t.maps h)),← r _ (i (t.maps h₀)),
    t.equation _ h,t.equation _ h₀,q]

public theorem Transfer.connected (t : Transfer f g U V u)
    (r : Principal f U a H) (s : Principal g V b G₀)
    (l : QuadraticLike g V W) (m : a ∈ M) (n : a ≠ 0) : b ∈ M := by
  by_contra i
  let S := H.symm '' frontier (body a)
  have j : S ⊆ cluster f U := image_subset_iff.mpr (cluster_nodes r m n)
  have p : IsPreconnected S := (rim m).image H.symm H.symm.continuous.continuousOn
  obtain ⟨x,k,v,e⟩ := opposite m n
  have q (y) (g : y ∈ frontier (body a)) : H (f (H.symm y)) = quad a y := by
    obtain ⟨_,_,u,_,d⟩ := r.near
    have h : H.symm y ∈ filled f U := by
      rw [← H.injective.mem_set_image,r.image,boundedSet_eq m,H.apply_symm_apply]
      exact (body_compact m).isClosed.frontier_subset g
    rw [d _ (u h),H.apply_symm_apply]
  apply e
  apply H.symm.injective
  apply t.keeps l s i p j (mem_image_of_mem _ k) (mem_image_of_mem _ v)
  apply H.injective
  rw [q x k,q (-x) v]
  simp only [quad,neg_sq]

/-- The only straightening data needed are at the connected base and
the proposed escaping member. They need not vary continuously. -/
public theorem Panel.has_center (s : Panel F J L c R)
    (v : w ∈ ball c R) (r : Principal (F c) (J c) a H)
    (k : Principal (F w) (J w) b G₀)
    (h : (0:ℂ) ∈ filled (F c) (J c)) (l : (0:ℂ) ∉ filled (F w) (J w)) :
    ∃ t ∈ ball c R, ∃ n, Ends (F t) (J t) (n+1) 0 := by
  by_contra! e
  have j := r.critical.mpr h
  have a₀ : a ≠ 0 := by
    intro z
    have x : (quad a)^[1] 0 = 0 := by simp [quad,z]
    have d := nodes r j x
    rw [← r.zero,H.symm_apply_apply] at d
    exact e c (mem_ball_self s.pos) 0 d
  obtain ⟨u,i⟩ := s.transfer e v
  exact l (k.critical.mp (i.connected r k (s.fiber _ v) j a₀))

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
