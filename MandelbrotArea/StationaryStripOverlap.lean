module

public import MandelbrotArea.StationaryForward
public import MandelbrotArea.StationaryOrbit
public import MandelbrotArea.StationaryIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multiplicity one on a fundamental region

A collision of distinct forward images gives a positive time difference
strictly below the period. In the limit this produces a nonidentity
affine map carrying one point of the compact set to another.
-/

open Set Filter Function Metric
open scoped Classical Topology

namespace MandelbrotArea.Periods.Stationary.Focus

/-- Complete the earlier visit to one return and retain the time difference. -/
private lemma collision (S : Focus) {K : Set ℂ}
    (bad : ¬ ForwardMultiplicity S.c S.p S.Ψ K 1) :
    ∃ k x z, k < S.p ∧ k ≠ 0 ∧ x ∈ K ∧ z ∈ K ∧ S.G k (S.Hret x) = S.Hret z := by
  unfold ForwardMultiplicity at bad
  obtain ⟨y,many⟩ := not_forall.mp bad
  obtain ⟨j,mj,k,mk,lt⟩ :=
    (Finset.one_lt_card_iff_nontrivial.mp (lt_of_not_ge many)).coe.exists_lt
  obtain ⟨_,z,hz,ez⟩ := Finset.mem_filter.mp mj
  obtain ⟨hk,x,hx,ex⟩ := Finset.mem_filter.mp mk
  have kp := Finset.mem_range.mp hk
  refine ⟨k-j,x,z,(Nat.sub_le _ _).trans_lt kp,(Nat.sub_pos_of_lt lt).ne',hx,hz,?_⟩
  have hit : S.G k x = S.G j z := congrArg S.back (ex.trans ez.symm)
  have shift : (S.G (S.p-j) ∘ S.G k) x = (S.G (S.p-j) ∘ S.G j) z :=
    congrArg (S.G (S.p-j)) hit
  rw [← S.G_mul, ← S.G_mul, Nat.sub_add_cancel (lt.trans kp).le,
    show S.p-j+k = k-j+S.p by omega, S.G_mul] at shift
  exact shift

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι}
  (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))

include mu in
/-- A compact set disjoint from all of its nonidentity translates has
eventual multiplicity at most one among the first period of images. -/
public theorem disjoint_overlap (K : Set ℂ) (hk : IsCompact K)
    (avoid : ∀ {k : ι → ℕ} {a b : ℂ}, Track A (U : Filter ι) k a b →
      a ≠ 0 → ∀ x ∈ K, a+b*x ∉ K) :
    ∀ᶠ i in (U : Filter ι), ForwardMultiplicity (A i).c (A i).p (A i).Ψ K 1 := by
  by_contra no
  obtain ⟨k,ev⟩ := ((Ultrafilter.eventually_not.mpr no).mono
    (fun i bad ↦ collision (A i) bad)).choice
  obtain ⟨x,ev⟩ := ev.choice
  obtain ⟨z,ev⟩ := ev.choice
  obtain ⟨u,hu,tu⟩ := take_limit (x := x) hk (ev.mono fun _ h ↦ h.2.2.1)
  obtain ⟨v,hv,tv⟩ := take_limit (x := z) hk (ev.mono fun _ h ↦ h.2.2.2.1)
  have left := (home mu tu).1
  have right := (home mu tv).1
  have lt := ev.mono fun _ h ↦ h.1
  obtain ⟨a,b,t⟩ := returning mu (k := k) lt (R := max (‖u‖+1) (‖v‖+1)) (by
    filter_upwards [ev,bound_lim left,bound_lim right] with i hit h g
    refine ⟨_,h.trans (le_max_left _ _),?_⟩
    rw [hit.2.2.2.2]
    exact g.trans (le_max_right _ _))
  have nonzero : a ≠ 0 := by
    have lower : 1/16 ≤ ‖a‖ := by
      apply ge_of_tendsto t.start.norm
      filter_upwards [ev] with i hit
      have sep := (A i).G_separated hit.1 (A i).pos hit.2.1
      have zero : (A i).G 0 0 = 0 := by
        rw [G_zero, Nat.add_zero, Nat.mod_eq_of_lt (A i).hh, B_zero]
      rwa [zero,dist_zero_right] at sep
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) lower)
  have eq : a+b*u = v := tendsto_nhds_unique_of_eventuallyEq
    (t.travel mu left).1 right (ev.mono fun _ h ↦ h.2.2.2.2)
  exact avoid t nonzero u hu (eq.symm ▸ hv)

include mu in
/-- In the translation case a compact subset of the open unit strip
meets no nontrivial integer translate. -/
public theorem strip_overlap
    (marks : E A U = Set.range (fun m : ℤ ↦ (m : ℂ)))
    (tr : ∀ {k : ι → ℕ} {a b : ℂ}, Track A (U : Filter ι) k a b → b = 1)
    (K : Set ℂ) (hk : IsCompact K) (sub : K ⊆ {x : ℂ | 0 < x.re ∧ x.re < 1}) :
    ∀ᶠ i in (U : Filter ι), ForwardMultiplicity (A i).c (A i).p (A i).Ψ K 1 := by
  apply disjoint_overlap mu K hk
  intro k a b t nz x hx hit
  have mem := t.mem
  rw [marks] at mem
  obtain ⟨m,rfl⟩ := mem
  rw [tr t,one_mul] at hit
  obtain ⟨lo,hi⟩ := sub hx
  obtain ⟨lo',hi'⟩ := sub hit
  rw [Complex.add_re,Complex.intCast_re] at lo' hi'
  have l : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith only [lo',hi])
  have r : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith only [lo,hi'])
  exact nz (by simp only [show m = 0 by omega, Int.cast_zero])

end MandelbrotArea.Periods.Stationary.Focus
