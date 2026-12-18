module

public import MandelbrotArea.AreaDensity
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First-return maps, Yoccoz puzzle partitions, and parapuzzle stopping-time laminarity

Formalizes the topological and dynamical puzzle infrastructure for Avila–Moreira
(arXiv:math/0306156, Appendix B, Theorem B.1):

* First-return domain returnDomain f U, minimal return time returnTime f U,
  and first-return map firstReturn f U, with openness of the return domain,
  measurability of return levels, and continuity on each return level.
* Dynamical puzzle cuts puzzleCut f U₀ Γ n and puzzle pieces
  puzzlePiece f U₀ Γ n x (connected components in ℂ), proved open, nested
  across depths, laminar (hence countable) at each depth, and respected by f
  when the puzzle graph Γ is forward-invariant.
* Abstract ParapuzzleChain with shrinking nested laminar open parameter pieces,
  proving the stopping-time laminarity theorem (stopped_laminar) from
  Avila–Moreira p. 38 and the full conditional assembly avila_moreira_NR_null_split
  combining NR_∞ (Lemma B.2) and NR_0 (Lemmas B.3–B.5 + CPhPa1).
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

/-! ### First-return maps -/

/-- Points in U that return to U under some positive iterate of f. -/
@[expose] public def returnDomain (f : ℂ → ℂ) (U : Set ℂ) : Set ℂ :=
  {x ∈ U | ∃ n : ℕ, 0 < n ∧ f^[n] x ∈ U}

/-- First positive return time to U under f (0 if the point never returns). -/
@[expose] public def returnTime (f : ℂ → ℂ) (U : Set ℂ) (x : ℂ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ f^[n] x ∈ U}

/-- The first-return map x ↦ f^[returnTime f U x] x. -/
@[expose] public def firstReturn (f : ℂ → ℂ) (U : Set ℂ) (x : ℂ) : ℂ :=
  f^[returnTime f U x] x

/-- Points in U whose first return time to U is exactly n (with n ≥ 1). -/
@[expose] public def returnLevel (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) : Set ℂ :=
  {x ∈ returnDomain f U | returnTime f U x = n}

public lemma returnDomain_subset (f : ℂ → ℂ) (U : Set ℂ) : returnDomain f U ⊆ U :=
  fun _ hx ↦ hx.1

public lemma isOpen_returnDomain {f : ℂ → ℂ} {U : Set ℂ}
    (hf : Continuous f) (hU : IsOpen U) : IsOpen (returnDomain f U) := by
  have heq : returnDomain f U = U ∩ ⋃ n : ℕ, (f^[n + 1]) ⁻¹' U := by
    ext x
    simp only [returnDomain, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨hxU, n, hn, hfn⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact ⟨hxU, k, hfn⟩
    · rintro ⟨hxU, k, hfk⟩
      exact ⟨hxU, k + 1, Nat.succ_pos k, hfk⟩
  rw [heq]
  exact hU.inter (isOpen_iUnion fun n ↦ hU.preimage (hf.iterate (n + 1)))

public lemma returnTime_pos {f : ℂ → ℂ} {U : Set ℂ} {x : ℂ} (hx : x ∈ returnDomain f U) :
    0 < returnTime f U x :=
  (Nat.sInf_mem hx.2).1

public lemma firstReturn_mem {f : ℂ → ℂ} {U : Set ℂ} {x : ℂ} (hx : x ∈ returnDomain f U) :
    firstReturn f U x ∈ U :=
  (Nat.sInf_mem hx.2).2

public lemma returnTime_le {f : ℂ → ℂ} {U : Set ℂ} {x : ℂ} {n : ℕ}
    (hn : 0 < n) (hfn : f^[n] x ∈ U) : returnTime f U x ≤ n :=
  Nat.sInf_le ⟨hn, hfn⟩

public lemma not_mem_of_lt_returnTime {f : ℂ → ℂ} {U : Set ℂ} {x : ℂ} {k : ℕ}
    (hk0 : 0 < k) (hkl : k < returnTime f U x) : f^[k] x ∉ U :=
  fun hmem ↦ (not_le_of_gt hkl) (returnTime_le hk0 hmem)

public lemma returnLevel_eq {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ} (hn : 0 < n) :
    returnLevel f U n = U ∩ (f^[n]) ⁻¹' U ∩ ⋂ k ∈ Finset.Ioo 0 n, (f^[k] ⁻¹' U)ᶜ := by
  ext x
  simp only [returnLevel, returnDomain, mem_ofPred_eq, mem_inter_iff, mem_preimage,
    mem_iInter, Finset.mem_Ioo, mem_compl_iff]
  constructor
  · rintro ⟨⟨hxU, hret⟩, htime⟩
    have hmem : 0 < n ∧ f^[n] x ∈ U := htime ▸ Nat.sInf_mem hret
    refine ⟨⟨hxU, hmem.2⟩, fun k ⟨hk0, hkn⟩ ↦ ?_⟩
    exact not_mem_of_lt_returnTime hk0 (htime.symm ▸ hkn)
  · rintro ⟨⟨hxU, hfn⟩, hmin⟩
    refine ⟨⟨hxU, ⟨n, hn, hfn⟩⟩, ?_⟩
    apply le_antisymm (returnTime_le hn hfn)
    by_contra hlt
    have hlt' : returnTime f U x < n := Nat.lt_of_not_le hlt
    have hpos : 0 < returnTime f U x := returnTime_pos ⟨hxU, ⟨n, hn, hfn⟩⟩
    exact hmin (returnTime f U x) ⟨hpos, hlt'⟩ (firstReturn_mem ⟨hxU, ⟨n, hn, hfn⟩⟩)

public lemma measurableSet_returnLevel {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (hf : Continuous f) (hU : IsOpen U) : MeasurableSet (returnLevel f U n) := by
  by_cases hn : n = 0
  · subst hn
    have hemp : returnLevel f U 0 = ∅ := by
      ext x
      simp only [returnLevel, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hx h0
      exact (returnTime_pos hx).ne' h0
    rw [hemp]
    exact MeasurableSet.empty
  · rw [returnLevel_eq (Nat.pos_of_ne_zero hn)]
    refine (hU.measurableSet.inter (hU.preimage (hf.iterate n)).measurableSet).inter ?_
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun k _ ↦
      (hU.preimage (hf.iterate k)).measurableSet.compl

public lemma returnLevel_pairwise_disjoint (f : ℂ → ℂ) (U : Set ℂ) :
    Pairwise (Disjoint on returnLevel f U) := by
  intro m n hmn
  change Disjoint (returnLevel f U m) (returnLevel f U n)
  rw [Set.disjoint_left]
  rintro x ⟨_, hm⟩ ⟨_, hn⟩
  exact hmn (hm.symm.trans hn)

public lemma iUnion_returnLevel (f : ℂ → ℂ) (U : Set ℂ) :
    ⋃ n : ℕ, returnLevel f U n = returnDomain f U := by
  ext x
  simp only [mem_iUnion, returnLevel, mem_ofPred_eq]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨returnTime f U x, hx, rfl⟩⟩

public lemma continuousOn_firstReturn_level {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (hf : Continuous f) : ContinuousOn (firstReturn f U) (returnLevel f U n) := by
  refine (hf.iterate n).continuousOn.congr fun x hx ↦ ?_
  simp only [firstReturn, hx.2]

/-! ### Dynamical puzzle partitions -/

/-- The depth-n puzzle complement U₀ \ ⋃_{k ≤ n} f^{-k}(Γ). -/
@[expose] public def puzzleCut (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (n : ℕ) : Set ℂ :=
  U₀ \ ⋃ k ∈ Finset.range (n + 1), (f^[k]) ⁻¹' Γ

/-- The depth-n puzzle piece containing x: the connected component of x in puzzleCut f U₀ Γ n. -/
@[expose] public def puzzlePiece (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (n : ℕ) (x : ℂ) : Set ℂ :=
  connectedComponentIn (puzzleCut f U₀ Γ n) x

public lemma puzzleCut_subset (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (n : ℕ) :
    puzzleCut f U₀ Γ n ⊆ U₀ := sdiff_subset

public lemma puzzleCut_antitone (f : ℂ → ℂ) (U₀ Γ : Set ℂ) {m n : ℕ} (hmn : m ≤ n) :
    puzzleCut f U₀ Γ n ⊆ puzzleCut f U₀ Γ m := by
  intro x ⟨hxU, hxΓ⟩
  refine ⟨hxU, fun h ↦ hxΓ ?_⟩
  simp only [mem_iUnion, Finset.mem_range, mem_preimage] at h ⊢
  obtain ⟨k, hk, hfk⟩ := h
  exact ⟨k, by omega, hfk⟩

public lemma isOpen_puzzleCut {f : ℂ → ℂ} {U₀ Γ : Set ℂ} (n : ℕ)
    (hf : Continuous f) (hU₀ : IsOpen U₀) (hΓ : IsClosed Γ) :
    IsOpen (puzzleCut f U₀ Γ n) := by
  refine hU₀.sdiff ?_
  exact (Finset.finite_toSet (Finset.range (n + 1))).isClosed_biUnion fun k _ ↦
    hΓ.preimage (hf.iterate k)

public lemma isOpen_puzzlePiece {f : ℂ → ℂ} {U₀ Γ : Set ℂ} (n : ℕ) (x : ℂ)
    (hf : Continuous f) (hU₀ : IsOpen U₀) (hΓ : IsClosed Γ) :
    IsOpen (puzzlePiece f U₀ Γ n x) :=
  (isOpen_puzzleCut n hf hU₀ hΓ).connectedComponentIn

public lemma mem_puzzlePiece_self {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {n : ℕ} {x : ℂ}
    (hx : x ∈ puzzleCut f U₀ Γ n) : x ∈ puzzlePiece f U₀ Γ n x :=
  mem_connectedComponentIn hx

public lemma puzzlePiece_subset_cut (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (n : ℕ) (x : ℂ) :
    puzzlePiece f U₀ Γ n x ⊆ puzzleCut f U₀ Γ n :=
  connectedComponentIn_subset _ _

public lemma puzzlePiece_antitone (f : ℂ → ℂ) (U₀ Γ : Set ℂ) {m n : ℕ} (hmn : m ≤ n) {x : ℂ} :
    puzzlePiece f U₀ Γ n x ⊆ puzzlePiece f U₀ Γ m x :=
  connectedComponentIn_mono x (puzzleCut_antitone f U₀ Γ hmn)

/-- At each depth n, distinct puzzle pieces are disjoint (laminar property). -/
public lemma puzzlePiece_laminar (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (n : ℕ) (x y : ℂ) :
    puzzlePiece f U₀ Γ n x = puzzlePiece f U₀ Γ n y ∨
      Disjoint (puzzlePiece f U₀ Γ n x) (puzzlePiece f U₀ Γ n y) := by
  by_cases hne : (puzzlePiece f U₀ Γ n x ∩ puzzlePiece f U₀ Γ n y).Nonempty
  · left
    obtain ⟨z, hzx, hzy⟩ := hne
    have hx : puzzlePiece f U₀ Γ n x = connectedComponentIn (puzzleCut f U₀ Γ n) z :=
      connectedComponentIn_eq hzx
    have hy : puzzlePiece f U₀ Γ n y = connectedComponentIn (puzzleCut f U₀ Γ n) z :=
      connectedComponentIn_eq hzy
    exact hx.trans hy.symm
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- The collection of all depth-n puzzle pieces is countable. -/
public theorem countable_puzzlePieces {f : ℂ → ℂ} {U₀ Γ : Set ℂ} (n : ℕ)
    (hf : Continuous f) (hU₀ : IsOpen U₀) (hΓ : IsClosed Γ) :
    (puzzlePiece f U₀ Γ n '' puzzleCut f U₀ Γ n).Countable := by
  refine countable_laminar_open ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨isOpen_puzzlePiece n x hf hU₀ hΓ, ⟨x, mem_puzzlePiece_self hx⟩⟩
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
    exact puzzlePiece_laminar f U₀ Γ n x y

/-- If f maps a depth-(n+1) puzzle piece into U₀, then f maps it into the depth-n
puzzle piece of f x. -/
public theorem mapsTo_puzzlePiece {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {n : ℕ} {x : ℂ}
    (hf : Continuous f)
    (hx : x ∈ puzzleCut f U₀ Γ (n + 1))
    (hmap : MapsTo f (puzzlePiece f U₀ Γ (n + 1) x) U₀) :
    MapsTo f (puzzlePiece f U₀ Γ (n + 1) x) (puzzlePiece f U₀ Γ n (f x)) := by
  have hsub : f '' puzzlePiece f U₀ Γ (n + 1) x ⊆ puzzleCut f U₀ Γ n := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hmap hy, ?_⟩
    simp only [mem_iUnion, Finset.mem_range, mem_preimage, not_exists]
    intro k hk hfk
    have hycut := puzzlePiece_subset_cut f U₀ Γ (n + 1) x hy
    have hnot := hycut.2
    simp only [mem_iUnion, Finset.mem_range, mem_preimage, not_exists] at hnot
    have hfk1 : f^[k + 1] y ∈ Γ := by
      rw [Function.iterate_succ_apply]
      exact hfk
    exact hnot (k + 1) (by omega) hfk1
  have hpre : IsPreconnected (f '' puzzlePiece f U₀ Γ (n + 1) x) :=
    isPreconnected_connectedComponentIn.image f hf.continuousOn
  have hfx : f x ∈ f '' puzzlePiece f U₀ Γ (n + 1) x :=
    mem_image_of_mem f (mem_puzzlePiece_self hx)
  have hcomp : f '' puzzlePiece f U₀ Γ (n + 1) x ⊆ puzzlePiece f U₀ Γ n (f x) :=
    hpre.subset_connectedComponentIn hfx hsub
  exact fun y hy ↦ hcomp (mem_image_of_mem f hy)

/-! ### Parapuzzle chains and Avila–Moreira Theorem B.1 assembly -/

/-- A nested laminar parapuzzle chain over a parameter set X ⊆ Λ₁ whose pieces
shrink to points at every λ ∈ X (Avila–Moreira Appendix B.1 & p. 38). -/
public structure ParapuzzleChain (Λ₁ X : Set ℂ) where
  piece : ℕ → ℂ → Set ℂ
  mem_self : ∀ n, ∀ c ∈ X, c ∈ piece n c
  subset_root : ∀ n, ∀ c ∈ X, piece n c ⊆ Λ₁
  isOpen_piece : ∀ n, ∀ c ∈ X, IsOpen (piece n c)
  nested : ∀ m n, m ≤ n → ∀ c ∈ X, piece n c ⊆ piece m c
  laminar : ∀ n, ∀ c₁ ∈ X, ∀ c₂ ∈ X, piece n c₁ = piece n c₂ ∨ Disjoint (piece n c₁) (piece n c₂)
  shrinks : ∀ c ∈ X, ∀ Y : Set ℂ, IsOpen Y → c ∈ Y → ∃ n : ℕ, piece n c ⊆ Y

namespace ParapuzzleChain

variable {Λ₁ X : Set ℂ} (P : ParapuzzleChain Λ₁ X)

/-- Minimal depth > k at which P.piece j c ⊆ Y (Avila–Moreira p. 38, μ(λ)). -/
@[expose] public def stopDepth (Y : Set ℂ) (k : ℕ) (c : ℂ) : ℕ :=
  sInf {j : ℕ | k < j ∧ P.piece j c ⊆ Y}

/-- Stopped parapuzzle piece Z[λ] = Λ_{μ(λ)}[λ] (Avila–Moreira p. 38). -/
@[expose] public def stoppedPiece (Y : Set ℂ) (k : ℕ) (c : ℂ) : Set ℂ :=
  P.piece (P.stopDepth Y k c) c

public lemma stopDepth_nonempty {Y : Set ℂ} {k : ℕ} {c : ℂ}
    (hc : c ∈ X) (hY : IsOpen Y) (hcY : c ∈ Y) :
    {j : ℕ | k < j ∧ P.piece j c ⊆ Y}.Nonempty := by
  obtain ⟨n, hn⟩ := P.shrinks c hc Y hY hcY
  refine ⟨max n (k + 1), by omega, (P.nested n (max n (k + 1)) (le_max_left _ _) c hc).trans hn⟩

public lemma stopDepth_gt {Y : Set ℂ} {k : ℕ} {c : ℂ}
    (hc : c ∈ X) (hY : IsOpen Y) (hcY : c ∈ Y) :
    k < P.stopDepth Y k c :=
  (Nat.sInf_mem (P.stopDepth_nonempty hc hY hcY)).1

public lemma stoppedPiece_subset {Y : Set ℂ} {k : ℕ} {c : ℂ}
    (hc : c ∈ X) (hY : IsOpen Y) (hcY : c ∈ Y) :
    P.stoppedPiece Y k c ⊆ Y :=
  (Nat.sInf_mem (P.stopDepth_nonempty hc hY hcY)).2

/-- Stopping-time laminarity (Avila–Moreira p. 38): the stopped parameter pieces
Z[λ] = Λ_{μ(λ)}[λ] for λ ∈ X are pairwise equal or disjoint. -/
public theorem stopped_laminar {Y : Set ℂ} {k : ℕ}
    (hY : IsOpen Y) (hXY : X ⊆ Y) :
    ∀ c₁ ∈ X, ∀ c₂ ∈ X,
      P.stoppedPiece Y k c₁ = P.stoppedPiece Y k c₂ ∨
      Disjoint (P.stoppedPiece Y k c₁) (P.stoppedPiece Y k c₂) := by
  intro c₁ hc₁ c₂ hc₂
  by_cases hne : (P.stoppedPiece Y k c₁ ∩ P.stoppedPiece Y k c₂).Nonempty
  · left
    obtain ⟨w, hw₁, hw₂⟩ := hne
    set m₁ := P.stopDepth Y k c₁
    set m₂ := P.stopDepth Y k c₂
    have hm₁_gt : k < m₁ := P.stopDepth_gt hc₁ hY (hXY hc₁)
    have hm₂_gt : k < m₂ := P.stopDepth_gt hc₂ hY (hXY hc₂)
    have hm₁_sub : P.piece m₁ c₁ ⊆ Y := P.stoppedPiece_subset hc₁ hY (hXY hc₁)
    have hm₂_sub : P.piece m₂ c₂ ⊆ Y := P.stoppedPiece_subset hc₂ hY (hXY hc₂)
    rcases le_total m₁ m₂ with hle | hle
    · have hw₂' : w ∈ P.piece m₁ c₂ := P.nested m₁ m₂ hle c₂ hc₂ hw₂
      have heq : P.piece m₁ c₁ = P.piece m₁ c₂ :=
        (P.laminar m₁ c₁ hc₁ c₂ hc₂).resolve_right
          (Set.not_disjoint_iff.mpr ⟨w, hw₁, hw₂'⟩)
      have hm₂_le : m₂ ≤ m₁ := Nat.sInf_le ⟨hm₁_gt, heq ▸ hm₁_sub⟩
      have hm_eq : m₁ = m₂ := le_antisymm hle hm₂_le
      simpa [stoppedPiece, m₁, m₂, hm_eq] using heq
    · have hw₁' : w ∈ P.piece m₂ c₁ := P.nested m₂ m₁ hle c₁ hc₁ hw₁
      have heq : P.piece m₂ c₁ = P.piece m₂ c₂ :=
        (P.laminar m₂ c₁ hc₁ c₂ hc₂).resolve_right
          (Set.not_disjoint_iff.mpr ⟨w, hw₁', hw₂⟩)
      have hm₁_le : m₁ ≤ m₂ := Nat.sInf_le ⟨hm₂_gt, heq.symm ▸ hm₂_sub⟩
      have hm_eq : m₁ = m₂ := le_antisymm hm₁_le hle
      simpa [stoppedPiece, m₁, m₂, hm_eq] using heq
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Avila–Moreira Theorem B.1 (NR₀ elimination): if volume Λ₁ ≠ ⊤, α < 1,
and beyond depth k every parapuzzle piece satisfies |X ∩ Λ_j[λ]| ≤ α |Λ_j[λ]|,
then volume X = 0. -/
public theorem null_of_uniform_density (hΛ₁ : volume Λ₁ ≠ ⊤) {α : ℝ} (hα : α < 1) {k : ℕ}
    (hdens : ∀ j > k, ∀ c ∈ X, volume (X ∩ P.piece j c) ≤ ENNReal.ofReal α * volume (P.piece j c)) :
    volume X = 0 := by
  have hXsub : X ⊆ Λ₁ := fun c hc ↦ P.subset_root 0 c hc (P.mem_self 0 c hc)
  have hXfin : volume X ≠ ⊤ := ne_top_of_le_ne_top hΛ₁ (measure_mono hXsub)
  refine null_of_laminar_density_lt_one hXfin hα fun Y hY hXY ↦ ?_
  refine ⟨P.stoppedPiece Y k, ?_, P.stopped_laminar hY hXY, ?_⟩
  · intro c hc
    exact ⟨P.mem_self _ c hc, P.stoppedPiece_subset hc hY (hXY hc), P.isOpen_piece _ c hc⟩
  · intro c hc
    exact hdens _ (P.stopDepth_gt hc hY (hXY hc)) c hc

end ParapuzzleChain

/-- Complete conditional assembly of Avila–Moreira Theorem B.1 (goal:4f6cde68):
if NR ⊆ NR_inf ∪ NR_zero, where NR_inf is covered by countably many exponentially
decaying laminar cascade families (Lemma B.2) and NR_zero is covered by countably many
parapuzzle chains with uniform density < 1 (Lemmas B.3–B.5 + CPhPa1), then volume NR = 0. -/
public theorem avila_moreira_NR_null_split {NR NR_inf NR_zero : Set ℂ}
    (hsplit : NR ⊆ NR_inf ∪ NR_zero)
    (hinf : ∃ (Λ : ℕ → Set ℂ) (E : ℕ → ℕ → Set ℂ) (C r : ℕ → ℝ),
      NR_inf ⊆ ⋃ m : ℕ, limsup (E m) atTop ∧
      ∀ m : ℕ, volume (Λ m) ≠ ⊤ ∧ 0 ≤ C m ∧ 0 ≤ r m ∧ r m < 1 ∧
        ∀ k : ℕ, ∃ Z : ℂ → Set ℂ,
          (∀ x ∈ E m k, x ∈ Z x ∧ Z x ⊆ Λ m ∧ IsOpen (Z x)) ∧
          (∀ x ∈ E m k, ∀ y ∈ E m k, Z x = Z y ∨ Disjoint (Z x) (Z y)) ∧
          (∀ x ∈ E m k, volume (E m k ∩ Z x) ≤ ENNReal.ofReal (C m * (r m) ^ k) * volume (Z x)))
    (hzero : ∃ (Λ X : ℕ → Set ℂ) (α : ℕ → ℝ) (k : ℕ → ℕ),
      NR_zero ⊆ ⋃ m : ℕ, X m ∧
      ∀ m : ℕ, volume (Λ m) ≠ ⊤ ∧ α m < 1 ∧
        ∃ P : ParapuzzleChain (Λ m) (X m),
          ∀ j > k m, ∀ c ∈ X m,
            volume (X m ∩ P.piece j c) ≤ ENNReal.ofReal (α m) * volume (P.piece j c)) :
    volume NR = 0 := by
  have hinf0 : volume NR_inf = 0 := by
    obtain ⟨Λ, E, C, r, hcov, hdata⟩ := hinf
    refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
    obtain ⟨hΛ, hC, hr0, hr1, hpart⟩ := hdata m
    exact laminar_borel_cantelli_null hΛ hC hr0 hr1 hpart
  have hzero0 : volume NR_zero = 0 := by
    obtain ⟨Λ, X, α, k, hcov, hdata⟩ := hzero
    refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
    obtain ⟨hΛ, hα, P, hdens⟩ := hdata m
    exact P.null_of_uniform_density hΛ hα hdens
  exact measure_mono_null hsplit (measure_union_null hinf0 hzero0)

end
end MandelbrotArea.Periods.Parapuzzle
