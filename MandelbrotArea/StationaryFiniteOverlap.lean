module

public import MandelbrotArea.StationaryZoomOverlap
public import MandelbrotArea.StationaryMarks
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Overlap controlled by the number of limiting marks

An offset between two visits to a common value returns a bounded point
to a bounded point. Its center must eventually lie near a limiting mark.
The separating distance makes the assignment of marks injective when
the visits are measured from the first one.
-/

open Set Filter Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι}

/-- On every compact set the moving marks eventually lie arbitrarily
close to the limiting configuration. -/
public theorem E_near {K : Set ℂ} (hk : IsCompact K) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in (U : Filter ι), ∀ x ∈ K, x ∈ (A i).Z → ∃ a ∈ E A U, dist x a < ε := by
  let V := ⋃ a ∈ E A U, ball a ε
  have op : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have sub : K ∩ Vᶜ ⊆ (E A U)ᶜ := by
    intro x hx m
    exact hx.2 (mem_iUnion₂.mpr ⟨x,m,mem_ball_self ep⟩)
  obtain ⟨δ,dp,h⟩ := E_clear (hk.inter_right op.isClosed_compl) sub
  filter_upwards [h] with i u x hx m
  by_contra ne
  have v : x ∈ Vᶜ := by
    intro l
    obtain ⟨a,m,h⟩ := mem_iUnion₂.mp l
    exact ne ⟨a,m,mem_ball.mp h⟩
  exact dp.not_ge ((u x ⟨hx,v⟩ x m).trans_eq (dist_self x))

/-- Completing an earlier visit to a full turn transfers the difference
of the visit times to two points in the returned compact set. -/
private lemma offset (S : Focus) {j k : ℕ} {x y : ℂ} (hj : j < S.p) (le : j ≤ k)
    (hit : S.Y k x = S.Y j y) :
    S.G (k-j) (S.Hret x) = S.Hret y := by
  have t := congrArg (S.G (S.p-j)) (show S.G k x = S.G j y from congrArg S.back hit)
  change (S.G (S.p-j) ∘ S.G k) x = (S.G (S.p-j) ∘ S.G j) y at t
  rw [← S.G_mul,← S.G_mul,
    Nat.sub_add_cancel hj.le,show S.p-j+k = k-j+S.p by omega,S.G_mul] at t
  exact t

/-- If the limiting configuration is finite, its cardinality bounds the
multiplicity on every fixed compact set along the ultrafilter. -/
public theorem finite_overlap
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (finite : (E A U).Finite) (K : Set ℂ) (hk : IsCompact K) :
    ∀ᶠ i in (U : Filter ι), ForwardMultiplicity (A i).c (A i).p (A i).Ψ K (E A U).ncard := by
  obtain ⟨R,sub⟩ := hk.isBounded.subset_closedBall (0:ℂ)
  let L := 1+R
  have ev := E_near (A:=A) (U:=U) (isCompact_closedBall 0 (L + 16*(L+1)))
    (by norm_num : (0:ℝ) < 1/64)
  filter_upwards [ev,contact mu L,return_close mu R zero_lt_one] with i near bound close y
  let S := A i
  have ret (x) (hx : x ∈ K) : ‖S.Hret x‖ ≤ L :=
    (norm_le_norm_sub_add _ x).trans
      (add_le_add (close x (sub hx)).1 (mem_closedBall_zero_iff.mp (sub hx)))
  let J := (Finset.range S.p).filter fun k ↦ y ∈ S.Y k '' K
  change J.card ≤ _
  rcases J.eq_empty_or_nonempty with h | nonempty
  · simp [h]
  let j := J.min' nonempty
  obtain ⟨m,z,hz,first⟩ := Finset.mem_filter.mp (J.min'_mem nonempty)
  have le (k) (h : k ∈ J) : j ≤ k := J.min'_le _ h
  have lt (k) (h : k ∈ J) : k-j < S.p :=
    (Nat.sub_le _ _).trans_lt (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have assign (k) (h : k ∈ J) : ∃ a ∈ E A U, dist (S.G (k-j) 0) a < 1/64 := by
    obtain ⟨_,x,hx,e⟩ := Finset.mem_filter.mp h
    have q := S.offset (Finset.mem_range.mp m) (le k h) (e.trans first.symm)
    have b := (bound _ (lt k h).le (S.Hret x) (ret x hx)
      (q.symm ▸ ret z hz)).2
    exact near _ (mem_closedBall_zero_iff.mpr b)
      ⟨_,Nat.mod_lt _ S.pos,(S.G_zero (k-j)).symm⟩
  choose! f mem small using assign
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f mem ?_ finite
  intro k hk n hn eq
  have a := small k hk
  rw [eq] at a
  have same : k-j = n-j := by
    by_contra ne
    have h := S.G_separated (lt k hk) (lt n hn) ne
    have u := dist_triangle_right (S.G (k-j) 0) (S.G (n-j) 0) (f n)
    linarith only [u,h,a,small n hn]
  have w := congrArg (· + j) same
  rwa [Nat.sub_add_cancel (le k hk),Nat.sub_add_cancel (le n hn)] at w

end MandelbrotArea.Periods.Stationary.Focus
