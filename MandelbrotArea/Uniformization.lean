module

public import MandelbrotArea.FullBranch
import Ray.Dynamics.Multiple
import Ray.Koebe.Koebe
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Positivity

/-!
# Uniformization of every attracting component

Images of inverse branches that meet are identical. Lifting through
every marked point and using connectedness gives surjectivity and
exactly one superattracting center per component.
-/

open Metric Set Filter Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

private structure Sheet (n : ℕ) where
  g : ℂ → ℂ
  p : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ g (ball 0 1)
  equation : ∀ t ∈ ball (0:ℂ) 1, cycleSystem n (g t,p t) = (0,t)

namespace Sheet

variable {n : ℕ} (s : Sheet n)

private lemma attr {t : ℂ} (h : t ∈ ball (0:ℂ) 1) :
    Attracts (s.g t) (s.p t) (n+1) ∧ mulAt (s.g t) (s.p t) (n+1) = t := by
  have e := s.equation t h
  have a := in_target.mp (show cycleSystem n (s.g t,s.p t) ∈ targetDisk by
    rw [e]; exact ⟨rfl,mem_ball_zero_iff.mp h⟩)
  exact ⟨a,congrArg Prod.snd e⟩

private lemma unique_value (r : Sheet n) {t u : ℂ} (ht : t ∈ ball (0:ℂ) 1)
    (hu : u ∈ ball (0:ℂ) 1) (e : s.g t = r.g u) : t = u := by
  obtain ⟨a,h⟩ := s.attr ht
  obtain ⟨b,k⟩ := r.attr hu
  rw [e] at a h
  exact h.symm.trans ((same_multiplier a b).trans k)

private lemma open_image : IsOpen (s.g '' ball 0 1) := by
  have inj : InjOn s.g (ball 0 1) := fun _ hx _ hy ↦ s.unique_value s hx hy
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have p := norm_pos_iff.mpr (inj.deriv_ne_zero isOpen_ball hz (s.analytic z hz))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  exact mem_of_superset (ball_mem_nhds _ (by positivity : 0 < r*‖deriv s.g z‖/4))
    ((koebe_quarter' (s.analytic.mono sub) (inj.mono sub)).trans (image_mono sub))

private lemma overlap (r : Sheet n) {x : ℂ}
    (h : x ∈ s.g '' ball 0 1) (k : x ∈ r.g '' ball 0 1) : EqOn s.g r.g (ball 0 1) := by
  obtain ⟨t,ht,rfl⟩ := h
  apply s.analytic.eqOn_of_preconnected_of_eventuallyEq r.analytic
    (convex_ball _ _).isPreconnected ht
  have co := (s.analytic t ht).continuousAt
  filter_upwards [isOpen_ball.eventually_mem ht,co.eventually (r.open_image.eventually_mem k)]
    with z hz hm
  obtain ⟨u,hu,e⟩ := hm
  exact e.symm.trans (congrArg r.g (s.unique_value r hz hu e.symm).symm)

private lemma through {c : ℂ} (h : c ∈ layer (n+1)) :
    ∃ s : Sheet n, c ∈ s.g '' ball 0 1 := by
  obtain ⟨p,a⟩ := mem_test.mp h.1
  have ex : ExactMark c p (n+1) := by
    refine ⟨a.fix,fun j p' l eq ↦ ?_⟩
    have hp : IsPeriodicPt (quad c) j p := eq
    have d := hp.minimalPeriod_dvd
    rw [layer_minimal h a] at d
    exact l.not_ge (Nat.le_of_dvd p' d)
  have t : mulAt c p (n+1) ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (mulAt_small a)
  have u : cycleSystem n (c,p) = (0,mulAt c p (n+1)) :=
    Prod.ext (sub_eq_zero.mpr ((state _ _ _).1.trans a.fix)) rfl
  obtain ⟨v,an,hv,sol⟩ := analytic_lift (interior_subset (domain_interior a ex)) t u
  exact ⟨⟨fun z ↦ (v z).1,fun z ↦ (v z).2,
    fun z hz ↦ analyticAt_fst.comp (an z hz),fun z hz ↦ (sol z hz).2⟩,
    _,t,congrArg Prod.fst hv⟩

private lemma onto {U : ↑components} (per : period U = n+1)
    (meet : (U.val ∩ s.g '' ball 0 1).Nonempty) : s.g '' ball 0 1 = U.val := by
  let S := s.g '' ball 0 1
  let others := ⋃ r : Sheet n, ⋃ _ : Disjoint S (r.g '' ball 0 1), r.g '' ball 0 1
  have op : IsOpen others := isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ r.open_image
  have dis : Disjoint S others := by
    apply disjoint_left.mpr
    intro z hz ho
    obtain ⟨r,d,hr⟩ := mem_iUnion₂.mp ho
    exact disjoint_left.mp d hz hr
  have sub : U.val ⊆ S ∪ others := by
    intro z hz
    have mem := period_spec U hz
    rw [per] at mem
    obtain ⟨r,hr⟩ := through mem
    by_cases d : Disjoint S (r.g '' ball 0 1)
    · exact Or.inr (mem_iUnion₂.mpr ⟨r,d,hr⟩)
    obtain ⟨w,hs,hw⟩ := not_disjoint_iff.mp d
    exact Or.inl (by unfold S; rw [(s.overlap r hs hw).image_eq]; exact hr)
  have conn : IsPreconnected U.val := by
    obtain ⟨x,_,hx⟩ := U.property
    rw [← hx]
    exact isPreconnected_connectedComponentIn
  apply Subset.antisymm _ (conn.subset_left_of_subset_union s.open_image op dis sub meet)
  obtain ⟨y,hy,hy'⟩ := meet
  have e : U.val = connectedComponentIn attracting y := by
    obtain ⟨x,_,hx⟩ := U.property
    rw [← hx] at hy ⊢
    exact connectedComponentIn_eq hy
  rw [e]
  apply ((convex_ball _ _).isPreconnected.image _ s.analytic.continuousOn).subset_connectedComponentIn hy'
  rintro _ ⟨z,hz,rfl⟩
  exact mem_iUnion.mpr ⟨_,mem_test.mpr ⟨_,(s.attr hz).1⟩⟩

private lemma critical_center : critical n (s.g 0) = 0 := by
  obtain ⟨a,m⟩ := s.attr (mem_ball_self zero_lt_one)
  obtain ⟨i,_,z,_⟩ := hit_zero n m
  have e : point (s.g 0) (s.p 0) i = 0 := z
  rw [← zero_start]
  calc
    _ = (quad (s.g 0))^[n+1] (point (s.g 0) (s.p 0) i) := by rw [e]
    _ = point (s.g 0) (s.p 0) i := by
      rw [point,← iterate_add_apply,Nat.add_comm,iterate_add_apply,a.fix]
    _ = 0 := e

end Sheet

public theorem component_center (U : ↑components) :
    ∃ a ∈ U.val, critical (period U-1) a = 0 := by
  obtain ⟨z,hz⟩ := component_nonempty U.property
  have h := period_spec U hz
  have per : period U = period U-1+1 := (Nat.sub_add_cancel (period_pos U)).symm
  rw [per] at h
  obtain ⟨s,hs⟩ := Sheet.through h
  exact ⟨s.g 0,by rw [← s.onto per ⟨z,hz,hs⟩]; exact mem_image_of_mem _ (mem_ball_self one_pos),
    s.critical_center⟩

public theorem Branch.onto {n : ℕ} {a : ℂ} (b : Branch a n 1) {U : ↑components}
    (ha : a ∈ U.val) (per : period U = n+1) : b.g '' ball 0 1 = U.val := by
  let s : Sheet n := ⟨b.g,b.p,b.analytic,b.equation⟩
  exact s.onto per ⟨a,ha,0,mem_ball_self zero_lt_one,b.center⟩

public theorem center_unique {U : ↑components} {a b : ℂ}
    (ha : a ∈ U.val) (hb : b ∈ U.val) (za : critical (period U-1) a = 0)
    (zb : critical (period U-1) b = 0) : a = b := by
  obtain ⟨f⟩ := full_branch za (first_center ha)
  have per : period U = period U-1+1 := (Nat.sub_add_cancel (period_pos U)).symm
  rw [← f.onto ha per] at hb
  obtain ⟨t,ht,rfl⟩ := hb
  have z := cycleSystem_center zb
  have ax := in_target.mp (show cycleSystem (period U-1) (f.g t,0) ∈ targetDisk by
    rw [z]; exact ⟨rfl,by simp⟩)
  have e := (f.multiplier ht).2.symm.trans ((same_multiplier (f.multiplier ht).1 ax).trans
    (orbit_from_zero (f.g t) (period U-1)).2)
  change t = 0 at e
  rw [e,f.center]

end
end MandelbrotArea.Periods
