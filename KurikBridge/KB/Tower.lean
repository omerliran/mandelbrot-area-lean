module

public import MLC.CkA
public import MLC.TnAD
public import MLC.TnMA

/-!
# Consecutive satellite levels from periodic contacts

A short periodic point of the central little filled set must be the marked
point of the restriction. Comparing two critical-value sectors then rules out
every intermediate copy. This identifies the full tail of the itinerary,
including the offset of its first level.
-/

@[expose] public section

open Set MLC
open MLC.Tun (Po Co Kn)
open MLC.HC (Kf)
open MLC.LitRen (SameOrb)

namespace MandelbrotArea.Kurik

local notation "𝕋" => Tn.TT Tn.dht

private lemma short_contact {c : ℂ} {n d : ℕ} {t t' : ℝ} {y y' α e β x : ℂ}
    {U W : Set ℂ} (Z : Tn.Zero c n t t' y y' α U W e β)
    (hd : 0 < d) (hdn : d < n) (hx : x ∈ Kf (f c)^[n] W)
    (hfix : (f c)^[d] x = x) :
    x = β ∧ SameOrb t t' := by
  have h := Z.meet (i := 0) (z := x) hd hdn ⟨x, hx, rfl⟩ ⟨x, hx, hfix⟩
  exact ⟨h.2.1, Z.same_of hd hdn h.1⟩

private lemma short_excluded {c : ℂ} {n d : ℕ} {t t' : ℝ} {y y' α e β x : ℂ}
    {U W : Set ℂ} (Z : Tn.Zero c n t t' y y' α U W e β)
    (hd : 0 < d) (hdn : d < n) (hfix : (f c)^[d] x = x)
    (hs : f c x ∈ StarRot.Sec (Btt.Rb c) y t t')
    (hv : f c x ∈ Kf (f c)^[n] U) : False := by
  have hx : x ∈ Kf (f c)^[n] W := by rw [Z.pre]; exact hv
  rw [(short_contact Z hd hdn hx hfix).1, Z.fβ] at hs
  exact connectedComponentIn_subset _ _ hs (Or.inl (Or.inl rfl))

private lemma contact_gap {c : ℂ} {d n : ℕ} {t t' : ℝ} {r : ℂ}
    (hrep : Fib.AllRep c) (hd : 0 < d) (hdn : d < n)
    (htouch : ∃ x ∈ Kn c n, (f c)^[d] x = x)
    (P : Po n t t' r) (hc : c ∈ Co n t t' r) :
    SameOrb t t' ∧ ∀ {m : ℕ} {s s' : ℝ} {u : ℂ},
      Po m s s' u → c ∈ Co m s s' u → d < m → n ≤ m := by
  obtain ⟨x, hx, hfix⟩ := htouch
  obtain ⟨y, y', α, U, W, e, β, Z⟩ := Tn.exists_zero P hc (Ck.not_root P hrep)
  obtain ⟨V, hq⟩ := Z.ql
  rw [Tn.kn_of Z.hn hq Z.zero Z.conn] at hx
  obtain ⟨rfl, hsat⟩ := short_contact Z hd hdn hx hfix
  refine ⟨hsat, fun {m s s' u} P' hc' hdm => le_of_not_gt fun hmn => ?_⟩
  obtain ⟨w, w', γ, U', W', a, b, Y⟩ := Tn.exists_zero P' hc' (Ck.not_root P' hrep)
  rcases Tn.tri hc.1 (Tn.inn_zero Z) (Tn.inn_zero Y) with
    ⟨_, he, _⟩ | ⟨hs, _, _, hv⟩ | ⟨hs, _, _, hv⟩
  · exact hmn.ne he.symm
  · exact short_excluded Z Y.hn hmn Y.βfix
      (by rw [Y.fβ]; exact hs) (by rw [Y.fβ]; exact hv)
  · exact short_excluded Y hd hdm hfix
      (by rw [Z.fβ]; exact hs) (by rw [Z.fβ]; exact hv)

/-- A strictly increasing sequence of renormalization periods whose central sets
contain contacts fixed at the previous times is a consecutive satellite tail
of the actual tuning itinerary. -/
theorem satellite_itinerary {c : MLC.M} {Q : ℕ → ℕ}
    (hQ : StrictMono Q) (hrep : Fib.AllRep c)
    (hmem : ∀ j, Q j ∈ renPeriods c)
    (htouch : ∀ j, ∃ x ∈ Kn c (Q (j+1)), (f c)^[Q j] x = x) :
    ∃ (l : ℕ → (𝕋).P) (k : ℕ), 0 < k ∧ (𝕋).Itin c l ∧
      (∀ j, (𝕋).lvlPeriod l (k+j) = Q j) ∧ ∀ j, (𝕋).satellite (l (k+j)) := by
  have hi : (renPeriods c).Infinite := Set.infinite_of_forall_exists_gt fun n =>
    ⟨Q (n+1), hmem _, (Nat.lt_succ_self n).trans_le (hQ.id_le _)⟩
  obtain ⟨l, hl⟩ := TuningData.InfRen.exists_itin (𝕋)
    (Wr.infRen_of (c := c) Ck.out.ren hi)
  have mono := Wr.lvl_mono l
  have S := Tn.sys Tn.dht
  have step (j i : ℕ) (he : (𝕋).lvlPeriod l i = Q j) :
      (𝕋).lvlPeriod l (i+1) = Q (j+1) ∧ (𝕋).satellite (l i) := by
    obtain ⟨t, t', r, P, hc⟩ := (Ck.mem_iff_copy hi _).mp (hmem (j+1))
    have hd : 0 < Q j := lt_trans Nat.zero_lt_one (hmem j).1
    have hlt := hQ (Nat.lt_succ_self j)
    obtain ⟨hsat, gap⟩ := contact_gap hrep hd hlt (htouch j) P hc
    obtain ⟨a, ha, _, kind⟩ := Wr.level_of S Tn.dht Ck.out.ren hl P hc
    have hia : i < a + 1 := mono.lt_iff_lt.mp (by rw [he, ← ha]; exact hlt)
    have hle : (𝕋).lvlPeriod l (i+1) ≤ Q (j+1) := by
      rw [ha]
      exact mono.monotone (Nat.succ_le_of_lt hia)
    obtain ⟨s, s', u, P', himg, _⟩ := Wr.copy_of S Tn.dht l i
    have hc' : (c : ℂ) ∈ Co ((𝕋).lvlPeriod l (i+1)) s s' u := by
      rw [himg]
      exact mem_image_of_mem _ (hl (i+1))
    have eq := le_antisymm hle (gap P' hc' (by rw [← he]; exact mono (Nat.lt_succ_self i)))
    have hidx : i = a := Nat.succ.inj (mono.injective (eq.trans ha))
    exact ⟨eq, by rw [hidx]; exact kind.mp hsat⟩
  have h0 := hmem 0
  rw [Ck.periods_eq hl] at h0
  obtain ⟨a, ha⟩ := h0
  have align : ∀ j, (𝕋).lvlPeriod l (a+1+j) = Q j := by
    intro j
    induction j with
    | zero => exact ha
    | succ j ih => exact (step j _ ih).1
  exact ⟨l, a+1, Nat.succ_pos _, hl, align, fun j => (step j _ (align j)).2⟩

end MandelbrotArea.Kurik
