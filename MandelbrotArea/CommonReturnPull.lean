module

public import MandelbrotArea.CommonReturnBasic
import MandelbrotArea.DiskLift
import MandelbrotArea.SimpleSeparate
import MandelbrotArea.SquaringChart
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Disk charts for critical pullbacks and common targets
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {E V U W : Set ℂ} {z : ℂ} {ψ φ f : ℂ → ℂ}

private lemma pull_open (h : DiskMap ψ E) : IsOpen E := by
  rw [← h.bij.image_eq]
  exact h.openImage _ isOpen_ball Subset.rfl

/-- A subdisk containing the critical value has a single pullback disk
inside the given quadratic-like restriction. -/
public theorem pull_disk (h : QuadraticLike f E V) (p : DiskMap φ W)
    (a : W ⊆ V) (b : Bornology.IsBounded W) (v : f 0 ∈ W) :
    ∃ ψ : ℂ → ℂ, DiskMap ψ (E ∩ f ⁻¹' W) ∧ ψ 0 = 0 := by
  have w : IsPreconnected W := by
    rw [← p.bij.image_eq]
    exact (convex_ball (0:ℂ) 1).isPreconnected.image φ p.analytic.continuousOn
  obtain ⟨γ,t,l⟩ := riemann (pull_open p) w b v (disk_hull p)
  obtain ⟨α,β,j,k,c,r⟩ := h.degree_two
  obtain ⟨g,an,m,eq⟩ := ReturnJet.factor_chart k t.analytic (t.bij.mapsTo.mono_right a)
  have inj : InjOn g disk := by
    intro x hx y hy e
    exact t.bij.injOn hx hy (by rw [← eq _ hx,← eq _ hy,e])
  have zero : g 0 = 0 := by
    apply k.bij.injOn (m Charts.center_mem) Charts.center_mem
    have v₀ := r 0 Charts.center_mem
    rw [c,zero_pow (by decide : 2 ≠ 0)] at v₀
    rw [eq 0 Charts.center_mem,l,v₀]
  obtain ⟨δ,u,e,_⟩ := square_chart an inj zero
  let D := squarePre (g '' disk)
  have sub : D ⊆ disk := by
    rintro x ⟨y,i,q⟩
    change g y = x^2 at q
    exact disk_unsquare (q ▸ m i)
  have bij : BijOn α D (E ∩ f ⁻¹' W) := by
    refine ⟨?_,j.bij.injOn.mono sub,?_⟩
    · intro x hx
      refine ⟨j.bij.mapsTo (sub hx),?_⟩
      obtain ⟨y,i,q⟩ := hx
      change g y = x^2 at q
      rw [mem_preimage,r _ (sub ⟨_,i,q⟩),← q,eq _ i]
      exact t.bij.mapsTo i
    rintro x ⟨i,q⟩
    obtain ⟨y,l',rfl⟩ := j.bij.surjOn i
    obtain ⟨z,i',q'⟩ := t.bij.surjOn q
    refine ⟨y,⟨z,i',?_⟩,rfl⟩
    exact k.bij.injOn (m i') (disk_square l') (by rw [eq _ i',q',r _ l'])
  refine ⟨α ∘ δ,DiskMap.of_bij ?_ (bij.comp u.bij),by simp [e,c]⟩
  exact fun x i ↦ (j.analytic _ (sub (u.bij.mapsTo i))).comp (u.analytic x i)

/-- Each component of the common target of two disk charts is a disk. -/
public theorem intersect_disk (h : DiskMap ψ E) (k : DiskMap φ U)
    (b : Bornology.IsBounded E) (s : z ∈ E) (t : z ∈ U) :
    ∃ f : ℂ → ℂ, DiskMap f (connectedComponentIn (E ∩ U) z) ∧ f 0 = z := by
  refine riemann ((pull_open h).inter (pull_open k)).connectedComponentIn
    isPreconnected_connectedComponentIn
    (b.subset ((connectedComponentIn_subset _ _).trans inter_subset_left))
    (mem_connectedComponentIn ⟨s,t⟩) (component_hull ?_)
  intro K v c a
  exact subset_inter (disk_hull h K (v.trans inter_subset_left) c a)
    (disk_hull k K (v.trans inter_subset_right) c a)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
