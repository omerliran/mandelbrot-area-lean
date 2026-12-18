module

public import MandelbrotArea.FlatDomain
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Properness and connected little filled Julia sets

A point with all returns in the closed phase disk actually returns to
the open source disk. This identifies two definitions of the little
filled set and allows the compact pullback argument to apply.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

public lemma iterate_entire (c : ℂ) (q : ℕ) : AnalyticOnNhd ℂ ((quad c)^[q]) univ := by
  intro z _
  induction q with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact (ih.pow 2).add analyticAt_const

public lemma iterate_open (c : ℂ) (q : ℕ) : IsOpenMap ((quad c)^[q]) := by
  have surj : Surjective (quad c) := by
    intro y
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (y-c) (by decide : 0 < (2:ℕ))
    exact ⟨z,by rw [quad,hz,sub_add_cancel]⟩
  apply (iterate_entire c q).is_constant_or_isOpenMap.resolve_left
  rintro ⟨w,h⟩
  obtain ⟨z,e⟩ := surj.iterate q (w+1)
  exact one_ne_zero (add_left_cancel (e.symm.trans ((h z).trans (add_zero w).symm)))

namespace Window

variable (W : Window)

@[expose] public def cuts (c : ℂ) (n : ℕ) :=
  {x : ℂ | ∀ i ≤ n, (quad c)^[W.q*i] x ∈ W.phase}

public lemma cuts_zero (c : ℂ) : W.cuts c 0 = W.phase := by
  ext z
  simp [cuts]

public lemma cuts_step (c : ℂ) (n : ℕ) : W.cuts c (n+1) ⊆ W.cuts c n :=
  fun _ hx _ hi ↦ hx _ (by omega)

public lemma cuts_sub (c : ℂ) (n : ℕ) : W.cuts c n ⊆ W.phase := fun _ hx ↦ by
  simpa using hx 0 (Nat.zero_le n)

public lemma little_cuts (c : ℂ) : W.little c = ⋂ n, W.cuts c n := by
  ext z
  exact ⟨fun h ↦ mem_iInter.mpr fun _ i _ ↦ h i,
    fun h i ↦ mem_iInter.mp h i i (le_refl i)⟩

public lemma cuts_preimage (c : ℂ) (n : ℕ) : W.cuts c (n+1) =
    W.phase ∩ ((quad c)^[W.q]) ⁻¹' (W.cuts c n) := by
  ext z
  constructor
  · intro hz
    refine ⟨W.cuts_sub c _ hz,fun i hi ↦ ?_⟩
    rw [← iterate_add_apply,← Nat.mul_succ]
    exact hz _ (by omega)
  · rintro ⟨hz,h⟩ i hi
    cases i with
    | zero => simpa using hz
    | succ i =>
      rw [Nat.mul_succ,iterate_add_apply]
      exact h i (by omega)

namespace Good
variable {W} {s : ℂ} (g : W.Good) (hs : ‖s‖ ≤ 3)
include g hs

public lemma preimage {K : Set ℂ} (t : K ⊆ W.target s) :
    W.phase ∩ ((quad (W.param s))^[W.q]) ⁻¹' K =
    W.domain ∩ ((quad (W.param s))^[W.q]) ⁻¹' K :=
  subset_antisymm (fun _ hx ↦ ⟨g.enters hs hx.1 (t hx.2),hx.2⟩)
    (fun _ hx ↦ ⟨ball_subset_closedBall hx.1,hx.2⟩)

public theorem quadraticLike :
    QuadraticLike ((quad (W.param s))^[W.q]) W.domain (W.target s) := by
  have co : Continuous ((quad (W.param s))^[W.q]) :=
    continuous_iff_continuousAt.mpr fun z ↦ (iterate_entire _ _ z (mem_univ z)).continuousAt
  have ot := g.disk_target hs
  refine ⟨isOpen_ball,ot.openImage _ isOpen_ball Subset.rfl,
    W.domain_closure.symm ▸ (show IsCompact W.phase from isCompact_closedBall _ _),
    by rw [W.domain_closure]; exact g.inside hs,(iterate_entire _ _).mono (subset_univ _),
    W.return_maps s,?_,W.src,W.dst s,W.src_bij,ot,by simp [src],fun z _ ↦ W.factor_sq s z⟩
  intro K t cp
  rw [← g.preimage hs t]
  exact (isCompact_closedBall _ _).inter_right (cp.isClosed.preimage co)

public theorem filled_eq : filled ((quad (W.param s))^[W.q]) W.domain = W.little (W.param s) := by
  ext z
  constructor
  · intro hz i
    rw [iterate_mul]
    exact ball_subset_closedBall (hz i)
  · intro hz i
    rw [← iterate_mul]
    apply g.enters hs (hz i)
    apply g.inside hs
    rw [← iterate_add_apply,Nat.add_comm,← Nat.mul_succ]
    exact hz (i+1)

public lemma compact_cuts (n : ℕ) : IsCompact (W.cuts (W.param s) n) := by
  induction n with
  | zero => rw [cuts_zero]; exact isCompact_closedBall _ _
  | succ n ih =>
    have sub := (W.cuts_sub (W.param s) n).trans (g.inside hs)
    rw [cuts_preimage,g.preimage hs sub]
    exact (g.quadraticLike hs).proper _ sub ih

public lemma connected_cuts (zero : 0 ∈ W.little (W.param s)) (n : ℕ) :
    IsPreconnected (W.cuts (W.param s) n) := by
  induction n with
  | zero => rw [cuts_zero]; exact (convex_closedBall _ _).isPreconnected
  | succ n ih =>
    have sub := (W.cuts_sub (W.param s) n).trans (g.inside hs)
    have cp := g.compact_cuts hs (n+1)
    rw [cuts_preimage,g.preimage hs sub] at cp ⊢
    have hit : (quad (W.param s))^[W.q] 0 ∈ W.cuts (W.param s) n :=
      fun i _ ↦ W.little_step zero i
    have iso := g.quadraticLike hs
    exact preconnected_preimage (continuous_iff_continuousAt.mpr
      fun z ↦ (iterate_entire _ _ z (mem_univ z)).continuousAt)
      (iterate_open _ _) isOpen_ball cp ih hit
      (fun _ x _ y a b ↦ (iso.critical_fiber x a).trans (iso.critical_fiber y b).symm)

public theorem little_compact : IsCompact (W.little (W.param s)) := by
  rw [little_cuts]
  exact (g.compact_cuts hs 0).of_isClosed_subset
    (isClosed_iInter fun n ↦ (g.compact_cuts hs n).isClosed) (iInter_subset _ _)

public theorem little_connected (zero : 0 ∈ W.little (W.param s)) :
    IsConnected (W.little (W.param s)) := by
  refine ⟨⟨0,zero⟩,?_⟩
  rw [little_cuts]
  exact nested_preconnected (W.cuts_step _) (g.compact_cuts hs) (g.connected_cuts hs zero)

end Good
end Window

end
end MandelbrotArea.Periods.Renorm
