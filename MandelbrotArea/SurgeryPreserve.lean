module

public import MandelbrotArea.SurgerySubchart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The perturbed target retains the entire original source
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Perturb

variable {W D A' : Set ℂ} {q : ℕ}


public lemma includes (g : IsPreconnected S) (i : IsOpen D)
    (m : (S ∩ D).Nonempty) (h : ∀ z ∈ S, z ∈ closure D → z ∈ D) : S ⊆ D := by
  intro x y
  by_contra k
  have q : S ⊆ D ∪ (closure D)ᶜ :=
    fun z v ↦ or_iff_not_imp_right.mpr fun d ↦ h z v (not_not.mp d)
  obtain ⟨_,_,b,e⟩ := g _ _ i isClosed_closure.isOpen_compl q m ⟨x,y,fun d ↦ k (h x y d)⟩
  exact e (subset_closure b)

public lemma chart_open (d : DiskMap φ U) : IsOpen U := by
  simpa only [d.bij.image_eq] using d.openImage disk isOpen_ball Subset.rfl

public lemma chart_connected (d : DiskMap φ U) : IsPreconnected (closure U) := by
  have v := (convex_ball (0:ℂ) 1).isPreconnected.image φ d.analytic.continuousOn
  rw [show ball (0:ℂ) 1 = Renorm.disk from rfl,d.bij.image_eq] at v
  exact v.closure

public lemma open_image_includes (h : IsPreconnected S)
    (p : 0 < r) (d : AnalyticOnNhd ℂ f (closedBall 0 r)) (g : InjOn f (ball 0 r))
    (k : f 0 ∈ S) (e : ∀ z ∈ sphere (0:ℂ) r, f z ∉ S) : S ⊆ f '' ball 0 r := by
  refine includes h (chart_open (chart_scaled p (d.mono ball_subset_closedBall) g))
    ⟨_,k,_,mem_ball_self p,rfl⟩ ?_
  intro y v j
  obtain ⟨z,m,rfl⟩ := closure_image d.continuousOn j
  exact ⟨z,mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp m)
    (fun a ↦ e z (mem_sphere.mpr a) v)),rfl⟩

variable (lvl : Level c (n+1) U W) (chart : Charts c n U W φ ψ)
include chart

public lemma boundary (d : s < 1) (k : closure U ⊆ ψ '' ball 0 s) :
    ∀ᶠ x in 𝓝 c, ∀ z ∈ sphere (0:ℂ) s, moved c n U ψ n x z ∉ closure U := by
  apply tube (isCompact_sphere _ _)
  intro z m
  have p := closedBall_subset_ball d (sphere_subset_closedBall m)
  refine (joint chart n c p) (isClosed_closure.isOpen_compl.mem_nhds
    (show moved c n U ψ n c z ∉ closure U from ?_))
  rw [end_at chart p]
  intro l
  obtain ⟨w,u,v⟩ := k l
  have q := chart.target.bij.injOn (ball_subset_ball d.le u) p v
  exact (mem_ball.mp (q ▸ u : z ∈ ball 0 s)).ne (mem_sphere.mp m)

include lvl

public lemma target (p : 0 < s) (d : s < 1) (k : closure U ⊆ ψ '' ball 0 s) :
    ∀ᶠ x in 𝓝 c, closure U ⊆ moved c n U ψ n x '' ball 0 s := by
  have y : critical n c ∈ U := by rw [← zero_start]; exact lvl.critical 1
  have t := (critical_entire n).continuous.continuousAt (x:=c)
  filter_upwards [boundary chart d k,injective chart d le_rfl,
    t (lvl.restriction.open_source.mem_nhds y)] with x u i l
  refine open_image_includes (chart_connected chart.source) p
    ((analytic chart _ _).mono (closedBall_subset_ball d)) (i.mono ball_subset_closedBall)
    ?_ u
  rw [initial chart]
  exact subset_closure l

end Perturb

end
end MandelbrotArea.Periods.Surgery
