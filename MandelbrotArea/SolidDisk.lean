module

public import MandelbrotArea.EntireHull
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The hull respects a univalent disk

An intermediate image circle misses the compact set. If that circle
lay in the hull, the maximum principle would bound the whole smaller
disk by a maximum already attained strictly inside it.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}

public lemma circle (d : DiskMap φ U) (k : IsCompact S) (m : S ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ S ⊆ φ '' ball 0 r := by
  have : Nonempty ↥(Ioo (0:ℝ) 1) := ⟨⟨1/2,by norm_num,by norm_num⟩⟩
  let O (r : ↥(Ioo (0:ℝ) 1)) := φ '' ball 0 r.val
  obtain ⟨u,v⟩ := k.elim_directed_cover O
    (fun r ↦ d.openImage _ isOpen_ball (ball_subset_ball r.property.2.le))
    (by
      intro x t
      obtain ⟨z,p,rfl⟩ := d.bij.surjOn (m t)
      obtain ⟨r,a,b⟩ := exists_between (mem_ball.mp p)
      exact mem_iUnion.mpr ⟨⟨r,dist_nonneg.trans_lt a,b⟩,z,mem_ball.mpr a,rfl⟩)
    (by
      intro i j
      rcases le_total i.val j.val with h|h
      · exact ⟨j,image_mono (ball_subset_ball h),Subset.rfl⟩
      · exact ⟨i,Subset.rfl,image_mono (ball_subset_ball h)⟩)
  exact ⟨u,u.property.1,u.property.2,v⟩

public lemma circle_out (d : DiskMap φ U) (k : IsCompact S) (a : S.Nonempty)
    (h : r < 1) (m : S ⊆ φ '' ball 0 r) : Disjoint (φ '' sphere 0 r) (solid S) := by
  have b : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball h
  have j := sphere_subset_closedBall.trans b
  have w : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have t := (isPreconnected_sphere w (0:ℂ) r).image φ (d.analytic.continuousOn.mono j)
  have s : φ '' sphere 0 r ⊆ interior (solid S) ∪ (solid S)ᶜ := by
    rintro _ ⟨x,l,rfl⟩
    apply or_iff_not_imp_right.mpr
    intro g
    refine room (not_not.mp g) k.isClosed ?_
    intro e
    obtain ⟨y,p,z⟩ := m e
    have u := d.bij.injOn ((ball_subset_closedBall.trans b) p) (j l) z
    exact (mem_ball.mp p).ne (u.symm ▸ mem_sphere.mp l)
  rcases t.subset_or_subset isOpen_interior (closed S).isOpen_compl
      (disjoint_left.mpr fun _ a u ↦ u (interior_subset a)) s with e|e
  · obtain ⟨z,p,g⟩ := k.exists_isMaxOn a continuous_norm.continuousOn
    have y : φ '' ball 0 r ⊆ closedBall 0 ‖z‖ := by
      rintro _ ⟨x,v,rfl⟩
      have c := d.analytic.continuousOn.mono (closure_ball_subset_closedBall.trans b)
      have f := d.analytic.differentiableOn.mono (ball_subset_closedBall.trans b)
      refine mem_closedBall_zero_iff.mpr
        (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ⟨f,c⟩ ?_ (subset_closure v))
      intro u i
      exact (interior_subset (e (mem_image_of_mem φ (frontier_ball_subset_sphere i)))) id
        differentiable_id _ (norm_nonneg _) (fun v hv ↦ g hv)
    have p' := interior_maximal y (d.openImage _ isOpen_ball (ball_subset_closedBall.trans b)) (m p)
    rw [interior_closedBall',mem_ball_zero_iff] at p'
    exact (lt_irrefl _ p').elim
  · exact disjoint_left.mpr fun _ m h ↦ e m h

public lemma exterior_open (s : IsClosed S) (b : S ⊆ A)
    (u : Disjoint (closure A \ A) (solid S)) : IsOpen (solid S \ A) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨m,n⟩
  have h : x ∉ closure A := fun v ↦ disjoint_left.mp u ⟨v,n⟩ m
  exact inter_mem (mem_interior_iff_mem_nhds.mp (room m s (fun v ↦ n (b v))))
    (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds h) (compl_subset_compl.mpr subset_closure))

public lemma small_disk (d : DiskMap φ U) (k : IsCompact S) (a : S.Nonempty)
    (m : S ⊆ U) : solid S ⊆ U := by
  obtain ⟨r,_,h,s⟩ := circle d k m
  let A := φ '' ball 0 r
  have b : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball h
  have i : ball (0:ℂ) r ⊆ disk := ball_subset_closedBall.trans b
  have o := d.openImage _ isOpen_ball i
  have e := circle_out d k a h s
  have p : Disjoint (closure A \ A) (solid S) := by
    refine e.mono_left ?_
    have q := (isCompact_closedBall (0:ℂ) r).image_of_continuousOn (d.analytic.continuousOn.mono b)
    rintro y ⟨j,v⟩
    obtain ⟨x,f,rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) q.isClosed j
    exact ⟨x,mem_sphere.mpr ((mem_closedBall.mp f).antisymm
      (not_lt.mp fun l ↦ v ⟨_,mem_ball.mpr l,rfl⟩)),rfl⟩
  have z : IsClopen (solid S \ A) :=
    ⟨(closed S).sdiff o,exterior_open k.isClosed s p⟩
  have y := isClopen_iff.mp z
  have u : solid S \ A = ∅ := y.resolve_right fun t ↦
    (show a.choose ∈ solid S \ A from t.symm ▸ mem_univ _).2 (s a.choose_spec)
  exact (sdiff_eq_empty.mp u).trans (image_subset_iff.mpr (d.bij.mapsTo.mono i Subset.rfl))

end
end MandelbrotArea.Periods.Renorm.Envelope
