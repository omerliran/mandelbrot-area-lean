module

public import KB.Tower
public import MLC.Main
public import MLC.FlR
public import MLC.PtZM

/-!
# Bounded satellite contacts and the shifted family of bushes

The original orbit need only be satellite from its first listed return
onward. One fixed tuning prefix relates the input parameter to the
all-satellite family. The level identity keeps its periods aligned with
the original sequence.
-/

public section

open Set Filter Topology MLC

namespace MandelbrotArea.Kurik

local notation "𝕋" => Tn.TT Tn.dht

private lemma frontier_of_rigid_itinerary {c : MLC.M} {l : ℕ → (𝕋).P}
    (hit : (𝕋).Itin c l) (hrig : ∀ d : MLC.M, (𝕋).Itin d l → d = c) :
    (c : ℂ) ∈ frontier MLC.M := by
  have hi : (renPeriods c).Infinite := by
    rw [Ck.periods_eq hit]
    exact infinite_range_of_injective ((Wr.lvl_mono l).injective.comp (add_left_injective 1))
  refine ⟨subset_closure c.2, fun hc => ?_⟩
  have h : connectedComponentIn (interior MLC.M) (c : ℂ) ∈ 𝓝[≠] (c : ℂ) :=
    mem_nhdsWithin_of_mem_nhds
      (isOpen_interior.connectedComponentIn.mem_nhds (mem_connectedComponentIn hc))
  obtain ⟨z, hz, hne⟩ := Filter.nonempty_of_mem (inter_mem h self_mem_nhdsWithin)
  have hM := interior_subset (connectedComponentIn_subset _ _ hz)
  have same : Wr.SameCopies c z := fun _ _ _ _ P hC =>
    Re.int_copy P hc hC (Fbr.mcM81 hi).2 hz
  exact hne (congrArg Subtype.val (hrig ⟨z,hM⟩
    ((Wr.sameCopies_iff (Tn.sys Tn.dht) Tn.dht Ck.out.ren hit).mp same)))

/-- The physical bush family on a bounded satellite itinerary has exactly
the levels of that itinerary. Both copies in the width construction can
be taken at the same parameter. -/
theorem bounded_satellite_family {d : MLC.M} {l : ℕ → (𝕋).P} {b : ℕ}
    (h : Wd.It b d l) :
    (∀ x : MLC.M, (𝕋).Itin x l → x = d) ∧ PBw.BddW d ∧
    ∃ K t t' ρ y, Pt.Fam K b d ((𝕋).lvlPeriod l) t t' ρ y := by
  have S := Tn.sys Tn.dht
  have hs := Wr.satFrom_zero S Tn.dht Ck.out.ren h.itin h.sat
  have hf : TuningData.FeigType (renPeriods d) b := by
    refine (𝕋).feigType_of_bounded ?_ h.le (fun _ hz => hz.1.le)
    intro n hn
    rw [Ck.periods_eq h.itin]
    exact ⟨n-1, congrArg ((𝕋).lvlPeriod l) (Nat.sub_add_cancel hn)⟩
  have hw := Wd.bddW_of
    (Wd.bounded_of Wd.growth Fl.stageEx Ct.countGoal_53 Nc.al waveBd) b d hs hf
  have same : Wr.SameCopies d d := fun _ _ _ _ _ hC => hC
  obtain ⟨n,t,t',ρ,y,_,K,_,h0,hm,_,_,hper,F,_⟩ :=
    Pt.fam_two (c := d) (c' := d) hs hf same hw hw
  rw [Wd.lvl_uniq h.itin h0 hm hper] at F
  refine ⟨fun x hx => ?_, hw, K, t, t', ρ, y, F⟩
  exact Bus.dlfib_of_wave waveBd b d x hs hf
    ((Wr.sameCopies_iff S Tn.dht Ck.out.ren h.itin).mpr hx)

/-- The initial prefix is a genuine hybrid restriction at period `Q 0`.
The bounded family lives at its straightening `d`, with physical period
`Q 0 * n j = Q j` at every level. Both parameters are on the frontier. -/
theorem bounded_contact_family {c : MLC.M} {Q : ℕ → ℕ} {b : ℕ}
    (hQ : StrictMono Q) (hrep : Fib.AllRep c)
    (hmem : ∀ j, Q j ∈ renPeriods c)
    (htouch : ∀ j, ∃ x ∈ Tun.Kn c (Q (j+1)), (f c)^[Q j] x = x)
    (hbd : ∀ j, Q (j+1) ≤ b * Q j) :
    ∃ (l : ℕ → (𝕋).P) (k : ℕ) (d : MLC.M) (n : ℕ → ℕ),
      0 < k ∧ (𝕋).Itin c l ∧ (𝕋).comp ((𝕋).pre l k) d = c ∧
      (𝕋).wordPeriod ((𝕋).pre l k) = Q 0 ∧
      (∃ U V N ψ β, Tn.HDat c (Q 0) d U V N ψ β) ∧
      Wd.It b d (fun j => l (k+j)) ∧ n = (𝕋).lvlPeriod (fun j => l (k+j)) ∧
      (∀ j, Q 0 * n j = Q j) ∧ (c : ℂ) ∈ frontier MLC.M ∧
      (d : ℂ) ∈ frontier MLC.M ∧ PBw.BddW d ∧
      ∃ K t t' ρ y, Pt.Fam K b d n t t' ρ y := by
  obtain ⟨l, k, hk, hit, he, hs⟩ := satellite_itinerary hQ hrep hmem htouch
  obtain ⟨d, hd, hit'⟩ := Wr.shift k hit
  have h : Wd.It b d (fun j => l (k+j)) := by
    refine ⟨hit', hs, fun j => ?_⟩
    have hle := hbd j
    have hp : 0 < (𝕋).lvlPeriod l (k+j) := by
      rw [he j]
      exact lt_trans Nat.zero_lt_one (hmem j).1
    rw [← he j, ← he (j+1), ← Nat.add_assoc, TuningData.lvlPeriod_succ,
      Nat.mul_comm b] at hle
    exact Nat.le_of_mul_le_mul_left hle hp
  obtain ⟨hrig, hw, fam⟩ := bounded_satellite_family h
  have hfr := frontier_of_rigid_itinerary hit' hrig
  have hfc : (c : ℂ) ∈ frontier MLC.M := by
    refine frontier_of_rigid_itinerary hit fun u hu => ?_
    obtain ⟨v, hv, hv'⟩ := Wr.shift k hu
    rw [hrig v hv', hd] at hv
    exact hv.symm
  have h0 : (𝕋).lvlPeriod l k = Q 0 := he 0
  have hp : (𝕋).wordPeriod ((𝕋).pre l k) = Q 0 := (Lit.lvl_eq l k).symm.trans h0
  refine ⟨l, k, d, _, hk, hit, hd, hp, ?_, h, rfl, fun j => ?_, hfc, hfr, hw, fam⟩
  · obtain ⟨w, i, hw'⟩ : ∃ w i, (𝕋).pre l k = w ++ [i] := by
      have hn : (𝕋).pre l k ≠ [] := by
        intro he'
        have hm := (𝕋).pre_length l k
        rw [he', List.length_nil] at hm
        exact hk.ne hm
      exact ⟨_, _, (List.dropLast_append_getLast hn).symm⟩
    obtain ⟨U,V,N,ψ,β,D,_⟩ := (Tn.sys Tn.dht).hdat Tn.dht w i (y := d)
      (.inl fun e => h.ne (Subtype.ext e))
    rw [← hw', hp, hd] at D
    exact ⟨U,V,N,ψ,β,D⟩
  · rw [← h0, ← Fl.lvl_shift, he j]

open Metric

/-- Geometry of the postcritical partitions at the shifted parameter, stated
using ordinary Euclidean diameters without conformal-width notation. -/
theorem shifted_bush_geometry {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ}
    {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (F : Pt.Fam K b c n t t' ρ y) :
    n 0 = 1 ∧
    (∀ j, n j ∣ n (j+1) ∧ n j < n (j+1) ∧ n (j+1) ≤ b * n j) ∧
    (∀ j i, IsCompact (Pt.Bs c n j i) ∧ IsConnected (Pt.Bs c n j i) ∧
      0 < diam (Pt.Bs c n j i) ∧ (f c)^[i] 0 ∈ Pt.Bs c n j i ∧
      f c '' Pt.Bs c n j i = Pt.Bs c n j (i+1) ∧
      Pt.Bs c n (j+1) i ⊆ Pt.Bs c n j i) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ j i k, i % n j ≠ k % n j →
      ∀ z ∈ Pt.Bs c n j i, ∀ w ∈ Pt.Bs c n j k,
        δ * max (diam (Pt.Bs c n j i)) (diam (Pt.Bs c n j k)) ≤ ‖z - w‖) ∧
    (∃ A : ℝ, 1 ≤ A ∧ ∀ j i k, k % n j = i % n j →
      diam (Pt.Bs c n j i) ≤ A * diam (Pt.Bs c n (j+1) k)) ∧
    (∃ h : ℕ, ∀ l ≥ h, ∀ j i, diam (Pt.Bs c n (j+l) i) ≤
      (1/2 : ℝ) * diam (Pt.Bs c n j i)) := by
  obtain ⟨δ,hδ,S⟩ := F.sep
  refine ⟨(F.chain 1 le_rfl).zero, fun j => ⟨F.dvd j,F.lt j,F.bdd j⟩,
    fun j i => ⟨(F.cont j i).cpt, (F.cont j i).conn, F.diam_pos j i,
      F.orb j i, ?_, F.sub j i⟩,
    ⟨δ,hδ,fun j i k h z hz w hw => ?_⟩, F.step, F.decay (by norm_num)⟩
  · exact Rg.bsh_img (F.chain (j+1) (Nat.succ_pos _)) i
  · rw [mul_max_of_nonneg _ _ hδ.le]
    refine max_le ?_ ?_
    · rw [norm_sub_rev]
      exact S j i z hz w (F.lit j k hw) (fun e => h ((F.mem hw).mp e).symm)
    · exact S j k w hw z (F.lit j i hz) (fun e => h ((F.mem hz).mp e))

end MandelbrotArea.Kurik
