module

public import MandelbrotArea.StationaryForward
public import MandelbrotArea.StationaryLabels
public import MandelbrotArea.StationaryZoomLimit
import Mathlib.Data.Finset.Max

/-!
# Overlap of forward charts from a fixed compact set

For each common image point, use its earliest visit as the origin of
the time indices. Completing that visit to a full return turns all
later visits into offsets between points of the returned compact set.
The shift of indices is injective even when the map is many-to-one.
-/

open Set Filter Function Metric
open scoped Classical Topology

namespace MandelbrotArea.Periods.Stationary.Focus

private lemma after_hit (S : Focus) {j k : ℕ} {z x : ℂ}
    (hj : j < S.p) (le : j ≤ k) (hit : S.Y k x = S.Y j z) :
    S.G (k-j) (S.Hret x) = S.Hret z := by
  have eq : S.G k x = S.G j z := congrArg S.back hit
  calc
    _ = S.G (k-j+S.p) x := by rw [S.G_mul]; rfl
    _ = S.G (S.p-j+k) x := by rw [show k-j+S.p = S.p-j+k by omega]
    _ = S.G (S.p-j+j) z := by rw [S.G_mul,S.G_mul,comp_apply,comp_apply,eq]
    _ = _ := by rw [Nat.sub_add_cancel hj.le]

private lemma overlap_count (S : Focus) {K : Set ℂ} {R : ℝ}
    (b : ∀ x ∈ K, ‖S.Hret x‖ ≤ R) (y : ℂ) :
    ((Finset.range S.p).filter fun k ↦ y ∈ S.Y k '' K).card ≤
      ((Finset.range S.p).filter fun k ↦ ∃ x : ℂ, ‖x‖ ≤ R ∧ ‖S.G k x‖ ≤ R).card := by
  let J := (Finset.range S.p).filter fun k ↦ y ∈ S.Y k '' K
  change J.card ≤ _
  rcases J.eq_empty_or_nonempty with e|ne
  · simp [e]
  let j := J.min' ne
  have first (k) (hk : k ∈ J) : j ≤ k := J.min'_le k hk
  obtain ⟨hj,z,hz,hit⟩ := Finset.mem_filter.mp (J.min'_mem ne)
  apply Finset.card_le_card_of_injOn (fun k ↦ k-j)
  · intro k hk
    obtain ⟨l,x,hx,eq⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.sub_le k j).trans_lt (Finset.mem_range.mp l)),S.Hret x,b x hx,?_⟩
    rw [S.after_hit (Finset.mem_range.mp hj) (first k hk) (eq.trans hit.symm)]
    exact b z hz
  intro k hk m hm t
  change k-j = m-j at t
  have eq := congrArg (· + j) t
  rwa [Nat.sub_add_cancel (first k hk),Nat.sub_add_cancel (first m hm)] at eq

/-- All forward charts together have bounded multiplicity on any fixed
compact set for multipliers tending to the unit circle. -/
public theorem zoom_overlap {ι : Type} {A : ι → Focus} {l : Filter ι}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1)) (K : Set ℂ) (k : IsCompact K) :
    ∃ N : ℕ, ∀ᶠ i in l, ForwardMultiplicity (A i).c (A i).p (A i).Ψ K N := by
  obtain ⟨R,sub⟩ := k.isBounded.subset_closedBall (0:ℂ)
  obtain ⟨N,labels⟩ := bounded_labels mu (1+R)
  refine ⟨N,?_⟩
  filter_upwards [labels,return_close mu R zero_lt_one] with i count close y
  have b (x) (hx : x ∈ K) : ‖(A i).Hret x‖ ≤ 1+R :=
    (norm_le_norm_sub_add _ x).trans
      (add_le_add (close x (sub hx)).1 (mem_closedBall_zero_iff.mp (sub hx)))
  exact ((A i).overlap_count b y).trans count

end MandelbrotArea.Periods.Stationary.Focus
