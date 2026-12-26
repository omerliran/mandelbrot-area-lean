module

public import MandelbrotArea.PrimaryLiftBasic
import Mathlib.Topology.Connected.Basic

/-!
# Primary inverse components along a marked tail

The return is injective after the first quadratic step. At each positive
residue a compact primary piece and its negative are separated, so a
connected lift touching the primary mark stays in that piece.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i : ℕ} {D K : Set ℂ} {c : ℂ} {s : ℝ}
  {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- On a positive leg the remaining iterate takes the chart back to
the initial target chart, which distinguishes its parameters. -/
public lemma Tower.injective (h : Tower b m c ψ φ s G) (q : 0 < i) (p : i ≤ m) :
    InjOn (quad c) (G i '' disk) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ e
  have t := congrArg ((quad c)^[m-i]) e
  rw [← iterate_succ_apply,← iterate_succ_apply,show (m-i).succ = m+1-i by omega,
    h.legs.lift i q p u hu,h.legs.lift i q p v hv] at t
  have eq : G 0 u = G 0 v := by rw [h.legs.first]; exact t
  exact congrArg (G i) ((h.legs.chart 0 (Nat.zero_le m)).bij.injOn hu hv eq)

private lemma connected_sign (d : IsCompact D) (nz : 0 ∉ D) (u : InjOn (quad c) D)
    (k : IsPreconnected K) (meet : (K ∩ D).Nonempty) (a : MapsTo (quad c) K (quad c '' D)) :
    K ⊆ D := by
  have sub : K ⊆ D ∪ Neg.neg ⁻¹' D := by
    intro x hx
    obtain ⟨y,hy,e⟩ := a hx
    have sq : x^2 = y^2 := add_right_cancel e.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with rfl|rfl
    · exact Or.inl hy
    exact Or.inr (by rwa [mem_preimage,neg_neg])
  intro x hx
  rcases sub hx with l|r
  · exact l
  obtain ⟨w,_,hw,hn⟩ := isPreconnected_closed_iff.mp k _ _ d.isClosed
    (d.isClosed.preimage continuous_neg) sub meet ⟨x,hx,r⟩
  have eq : -w = w := u hn hw (by simp only [quad,neg_sq])
  exact (nz (neg_eq_self.mp eq ▸ hw)).elim

/-- A connected tail lifting the next piece through the indicated
mark gains one level precisely at the central residue. -/
public lemma Tower.tails (h : Tower b m c ψ φ s G) (p : i ≤ m) (q : 0 < m) (j : ℕ)
    (k : IsPreconnected K) (z : (quad c)^[i] 0 ∈ K)
    (a : MapsTo (quad c) K (piece m c ψ φ s G ((i+1)%(m+1)) j)) :
    K ⊆ piece m c ψ φ s G i (j + if i=0 then 1 else 0) := by
  have w := h.full.weak (0+1+j)
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · rw [ite_eq_left rfl,← h.legs.inverse w h.slice q j]
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ q)] at a
    exact a
  rw [ite_eq_right hp.ne',Nat.add_zero]
  rw [← h.legs.forward w h.slice hp p j] at a
  have mark (l : ℕ) (u : l ≤ m) : (quad c)^[l] 0 ∈ piece m c ψ φ s G l j := by
    simpa only [zero_mul,zero_add] using
      interior_subset (h.legs.orbit w h.slice (l := 0) (j := j) u le_rfl)
  have nz : 0 ∉ piece m c ψ φ s G i j :=
    disjoint_left.mp (h.legs.piece_disjoint h.full.base hp p s j j) (mark 0 (Nat.zero_le m))
  exact connected_sign (h.legs.piece_compact w h.slice p j) nz
    ((h.injective hp p).mono (image_mono inter_subset_left)) k ⟨_,z,mark i p⟩ a

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
