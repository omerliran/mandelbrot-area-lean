module

public import MandelbrotArea.YoccozPuzzle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Principal nest and central cascade structure for Yoccoz puzzles

Formalizes the dynamical principal nest and central cascade decomposition from
Avila–Moreira (arXiv:math/0306156, Appendix B, pp. 34–38), built directly on
`PuzzleSystem.lean`, `YoccozPuzzle.lean`, `ConformalModulus.lean`, and
`AreaDensity.lean`:

* General principal nest `principalDepth`, `principalPiece`, `principalReturnTime`,
  and `principalAnnulus` for any puzzle system `(f, U₀, Γ)` around a point `x₀`.
* Unconditional structural theorems: monotonicity of depths, nesting of pieces,
  monotonicity of return times, exact equivalence between central returns and
  constant return times (`isCentralReturn_iff_returnTime_eq`), strict return-time
  growth at non-central returns, divergence of return times under infinitely many
  non-central returns (`tendsto_principalReturnTime_of_infinitely_many_noncentral`),
  and the maximal central cascade decomposition (`cascadeStart`, `cascadeEnd`,
  strictly increasing return times across cascades).
* Pairwise disjointness and exhaustion of `principalAnnulus`, plus the finite-sum
  Grötzsch superadditivity inequality along the principal nest
  (`grotzsch_principalNest_sum`, wired into `ConformalModulus.grotzsch_add`).
* Concrete Yoccoz specializations (`yoccozPrincipalDepth`, `yoccozPrincipalPiece`,
  `yoccozPrincipalReturnTime`, `yoccozPrincipalAnnulus`), including openness,
  finiteness of measure, exact first-return iterate mapping
  (`mapsTo_iterate_yoccozPrincipalPiece`), and zero-measure intersection under
  divergent modulus bounds.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real BigOperators

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### General principal nest for a puzzle system -/

/-- Principal nest depth sequence starting at depth `d₀` around `x₀`:
`d_{k+1} = d_k + returnTime f (puzzlePiece f U₀ Γ d_k x₀) x₀`. -/
@[expose] public def principalDepth (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) : ℕ → ℕ
  | 0 => d₀
  | k + 1 =>
    let dk := principalDepth f U₀ Γ d₀ x₀ k
    dk + returnTime f (puzzlePiece f U₀ Γ dk x₀) x₀

/-- The `k`-th principal nest puzzle piece `Y_k = P_{d_k}(x₀)`. -/
@[expose] public def principalPiece (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) (k : ℕ) :
    Set ℂ :=
  puzzlePiece f U₀ Γ (principalDepth f U₀ Γ d₀ x₀ k) x₀

/-- First return time `r_k` of `x₀` to the `k`-th principal nest piece `Y_k`. -/
@[expose] public def principalReturnTime (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) (k : ℕ) :
    ℕ :=
  returnTime f (principalPiece f U₀ Γ d₀ x₀ k) x₀

/-- The `k`-th principal annulus `A_k = Y_k \ Y_{k+1}`. -/
@[expose] public def principalAnnulus (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) (k : ℕ) :
    Set ℂ :=
  principalPiece f U₀ Γ d₀ x₀ k \ principalPiece f U₀ Γ d₀ x₀ (k + 1)

public lemma principalDepth_zero (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) :
    principalDepth f U₀ Γ d₀ x₀ 0 = d₀ := rfl

public lemma principalDepth_succ (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) (k : ℕ) :
    principalDepth f U₀ Γ d₀ x₀ (k + 1) =
      principalDepth f U₀ Γ d₀ x₀ k + principalReturnTime f U₀ Γ d₀ x₀ k := rfl

public lemma principalDepth_mono (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) :
    Monotone (principalDepth f U₀ Γ d₀ x₀) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

public lemma principalPiece_antitone (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) :
    Antitone (principalPiece f U₀ Γ d₀ x₀) :=
  fun _ _ h ↦ puzzlePiece_antitone f U₀ Γ (principalDepth_mono f U₀ Γ d₀ x₀ h)

public lemma principalReturnTime_pos {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ} {k : ℕ}
    (hrec : x₀ ∈ returnDomain f (principalPiece f U₀ Γ d₀ x₀ k)) :
    0 < principalReturnTime f U₀ Γ d₀ x₀ k :=
  returnTime_pos hrec

public lemma principalDepth_strictMono {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hrec : ∀ k, x₀ ∈ returnDomain f (principalPiece f U₀ Γ d₀ x₀ k)) :
    StrictMono (principalDepth f U₀ Γ d₀ x₀) :=
  strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_add_of_pos_right (principalReturnTime_pos (hrec k))

/-- Return times along the principal nest are unconditionally monotone increasing
whenever `x₀` returns to `Y_{k₂}`. -/
public theorem principalReturnTime_mono {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hrec : x₀ ∈ returnDomain f (principalPiece f U₀ Γ d₀ x₀ k₂)) :
    principalReturnTime f U₀ Γ d₀ x₀ k₁ ≤ principalReturnTime f U₀ Γ d₀ x₀ k₂ := by
  have hpos : 0 < principalReturnTime f U₀ Γ d₀ x₀ k₂ := returnTime_pos hrec
  have hmem : f^[principalReturnTime f U₀ Γ d₀ x₀ k₂] x₀ ∈
      principalPiece f U₀ Γ d₀ x₀ k₁ :=
    principalPiece_antitone f U₀ Γ d₀ x₀ hk (firstReturn_mem hrec)
  exact returnTime_le hpos hmem

/-! ### Central vs. non-central returns and central cascades -/

/-- Level `k` of the principal nest is a *central return* if the first return of `x₀`
to `Y_k` already lands inside the next principal piece `Y_{k+1}`. -/
@[expose] public def IsCentralReturn (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) (k : ℕ) :
    Prop :=
  firstReturn f (principalPiece f U₀ Γ d₀ x₀ k) x₀ ∈ principalPiece f U₀ Γ d₀ x₀ (k + 1)

/-- Exact characterization of central returns: under recurrence at levels `k` and `k + 1`,
level `k` is central iff `r_{k+1} = r_k`. -/
public theorem isCentralReturn_iff_returnTime_eq {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    {k : ℕ}
    (hrec_k : x₀ ∈ returnDomain f (principalPiece f U₀ Γ d₀ x₀ k))
    (hrec_succ : x₀ ∈ returnDomain f (principalPiece f U₀ Γ d₀ x₀ (k + 1))) :
    IsCentralReturn f U₀ Γ d₀ x₀ k ↔
      principalReturnTime f U₀ Γ d₀ x₀ (k + 1) = principalReturnTime f U₀ Γ d₀ x₀ k := by
  constructor
  · intro hcent
    have hle1 : principalReturnTime f U₀ Γ d₀ x₀ (k + 1) ≤
        principalReturnTime f U₀ Γ d₀ x₀ k :=
      returnTime_le (returnTime_pos hrec_k) hcent
    have hle2 : principalReturnTime f U₀ Γ d₀ x₀ k ≤
        principalReturnTime f U₀ Γ d₀ x₀ (k + 1) :=
      principalReturnTime_mono (Nat.le_succ k) hrec_succ
    exact le_antisymm hle1 hle2
  · intro heq
    unfold IsCentralReturn firstReturn
    change f^[principalReturnTime f U₀ Γ d₀ x₀ k] x₀ ∈ principalPiece f U₀ Γ d₀ x₀ (k + 1)
    rw [← heq]
    exact firstReturn_mem hrec_succ

/-- Non-central returns are precisely the levels where the return time strictly increases. -/
public theorem not_isCentralReturn_iff_returnTime_lt {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ}
    {x₀ : ℂ} {k : ℕ}
    (hrec_k : x₀ ∈ returnDomain f (principalPiece f U₀ Γ d₀ x₀ k))
    (hrec_succ : x₀ ∈ returnDomain f (principalPiece f U₀ Γ d₀ x₀ (k + 1))) :
    ¬IsCentralReturn f U₀ Γ d₀ x₀ k ↔
      principalReturnTime f U₀ Γ d₀ x₀ k < principalReturnTime f U₀ Γ d₀ x₀ (k + 1) := by
  rw [isCentralReturn_iff_returnTime_eq hrec_k hrec_succ]
  have hle := principalReturnTime_mono (Nat.le_succ k) hrec_succ
  constructor
  · intro hne
    exact lt_of_le_of_ne hle (Ne.symm hne)
  · intro hlt
    exact (ne_of_lt hlt).symm

/-- If there are infinitely many non-central returns (the non-renormalizable condition
in Avila–Moreira Appendix B), then the principal return times diverge to `+∞`. -/
public theorem tendsto_principalReturnTime_of_infinitely_many_noncentral
    {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hrec : ∀ k, x₀ ∈ returnDomain f (principalPiece f U₀ Γ d₀ x₀ k))
    (hnc : ∀ N, ∃ k ≥ N, ¬IsCentralReturn f U₀ Γ d₀ x₀ k) :
    Tendsto (principalReturnTime f U₀ Γ d₀ x₀) atTop atTop := by
  have hstep : ∀ M : ℕ, ∃ k : ℕ, M ≤ principalReturnTime f U₀ Γ d₀ x₀ k := by
    intro M
    induction M with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨k₀, hk₀⟩ := ih
      obtain ⟨k, hk_ge, hk_nc⟩ := hnc k₀
      have hmono : principalReturnTime f U₀ Γ d₀ x₀ k₀ ≤ principalReturnTime f U₀ Γ d₀ x₀ k :=
        principalReturnTime_mono hk_ge (hrec k)
      have hlt : principalReturnTime f U₀ Γ d₀ x₀ k < principalReturnTime f U₀ Γ d₀ x₀ (k + 1) :=
        (not_isCentralReturn_iff_returnTime_lt (hrec k) (hrec (k + 1))).mp hk_nc
      exact ⟨k + 1, by omega⟩
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  obtain ⟨k, hk⟩ := hstep M
  exact ⟨k, fun j hj ↦ le_trans hk (principalReturnTime_mono hj (hrec j))⟩

/-- A maximal central cascade `[a, b]`: every return in `[a, b)` is central,
and the exit return `b` is non-central. -/
@[expose] public def IsCentralCascade (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ)
    (a b : ℕ) : Prop :=
  a ≤ b ∧
    (∀ k, a ≤ k → k < b → IsCentralReturn f U₀ Γ d₀ x₀ k) ∧
    ¬IsCentralReturn f U₀ Γ d₀ x₀ b

/-- Across a central cascade `[a, b]`, the principal return time is constant and equal to
`r_a`, and strictly increases at `b + 1`. -/
public theorem principalReturnTime_const_on_cascade {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ}
    {x₀ : ℂ} {a b : ℕ}
    (hrec : ∀ k, x₀ ∈ returnDomain f (principalPiece f U₀ Γ d₀ x₀ k))
    (hcasc : IsCentralCascade f U₀ Γ d₀ x₀ a b) :
    (∀ k, a ≤ k → k ≤ b →
      principalReturnTime f U₀ Γ d₀ x₀ k = principalReturnTime f U₀ Γ d₀ x₀ a) ∧
    principalReturnTime f U₀ Γ d₀ x₀ a < principalReturnTime f U₀ Γ d₀ x₀ (b + 1) := by
  have hconst : ∀ k, a ≤ k → k ≤ b →
      principalReturnTime f U₀ Γ d₀ x₀ k = principalReturnTime f U₀ Γ d₀ x₀ a := by
    intro k hak hkb
    induction k with
    | zero =>
      have : a = 0 := by omega
      subst this; rfl
    | succ m ih =>
      by_cases hma : a ≤ m
      · have hcent : IsCentralReturn f U₀ Γ d₀ x₀ m := hcasc.2.1 m hma (by omega)
        rw [(isCentralReturn_iff_returnTime_eq (hrec m) (hrec (m + 1))).mp hcent]
        exact ih hma (by omega)
      · have : a = m + 1 := by omega
        rw [this]
  refine ⟨hconst, ?_⟩
  rw [← hconst b hcasc.1 le_rfl]
  exact (not_isCentralReturn_iff_returnTime_lt (hrec b) (hrec (b + 1))).mp hcasc.2.2

section Cascades
open Classical

/-- Inductively indexed sequence of maximal central cascade start levels, given
infinitely many non-central returns. -/
@[expose] public def cascadeStart {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hnc : ∀ N, ∃ k ≥ N, ¬IsCentralReturn f U₀ Γ d₀ x₀ k) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let a := cascadeStart hnc j
    Nat.find (hnc a) + 1

/-- End level (non-central exit) of the `j`-th maximal central cascade. -/
@[expose] public def cascadeEnd {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hnc : ∀ N, ∃ k ≥ N, ¬IsCentralReturn f U₀ Γ d₀ x₀ k) (j : ℕ) : ℕ :=
  Nat.find (hnc (cascadeStart hnc j))

public theorem isCentralCascade_indexed {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hnc : ∀ N, ∃ k ≥ N, ¬IsCentralReturn f U₀ Γ d₀ x₀ k) (j : ℕ) :
    IsCentralCascade f U₀ Γ d₀ x₀ (cascadeStart hnc j) (cascadeEnd hnc j) := by
  have hspec := Nat.find_spec (hnc (cascadeStart hnc j))
  refine ⟨hspec.1, ?_, hspec.2⟩
  intro k hk_ge hk_lt
  have hmin := Nat.find_min (hnc (cascadeStart hnc j)) hk_lt
  by_contra hnot
  exact hmin ⟨hk_ge, hnot⟩

public lemma cascadeStart_strictMono {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hnc : ∀ N, ∃ k ≥ N, ¬IsCentralReturn f U₀ Γ d₀ x₀ k) :
    StrictMono (cascadeStart hnc) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have hle : cascadeStart hnc j ≤ cascadeEnd hnc j := (isCentralCascade_indexed hnc j).1
    change cascadeStart hnc j < cascadeEnd hnc j + 1
    omega

/-- The principal return time strictly increases from each central cascade to the next. -/
public theorem principalReturnTime_cascadeStart_strictMono
    {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hrec : ∀ k, x₀ ∈ returnDomain f (principalPiece f U₀ Γ d₀ x₀ k))
    (hnc : ∀ N, ∃ k ≥ N, ¬IsCentralReturn f U₀ Γ d₀ x₀ k) :
    StrictMono (fun j ↦ principalReturnTime f U₀ Γ d₀ x₀ (cascadeStart hnc j)) :=
  strictMono_nat_of_lt_succ fun j ↦
    (principalReturnTime_const_on_cascade hrec (isCentralCascade_indexed hnc j)).2

end Cascades

/-! ### Principal annuli and Grötzsch superadditivity along the principal nest -/

public lemma principalAnnulus_pairwise_disjoint (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) :
    Pairwise (Disjoint on principalAnnulus f U₀ Γ d₀ x₀) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  change Disjoint (principalAnnulus f U₀ Γ d₀ x₀ i) (principalAnnulus f U₀ Γ d₀ x₀ j)
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hsub : principalPiece f U₀ Γ d₀ x₀ j ⊆ principalPiece f U₀ Γ d₀ x₀ (i + 1) :=
    principalPiece_antitone f U₀ Γ d₀ x₀ (Nat.succ_le_of_lt hlt)
  exact hzi.2 (hsub hzj.1)

public theorem biUnion_principalAnnulus (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) (n : ℕ) :
    (⋃ k ∈ Finset.range n, principalAnnulus f U₀ Γ d₀ x₀ k) =
      principalPiece f U₀ Γ d₀ x₀ 0 \ principalPiece f U₀ Γ d₀ x₀ n := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hrange : (⋃ k ∈ Finset.range (m + 1), principalAnnulus f U₀ Γ d₀ x₀ k) =
        principalAnnulus f U₀ Γ d₀ x₀ m ∪
          ⋃ k ∈ Finset.range m, principalAnnulus f U₀ Γ d₀ x₀ k := by
      rw [Finset.range_add_one]
      simp
    rw [hrange, ih]
    ext z
    simp only [mem_union, Set.mem_sdiff, principalAnnulus]
    constructor
    · rintro (⟨hzm, hzms⟩ | ⟨hz0, hzm⟩)
      · exact ⟨principalPiece_antitone f U₀ Γ d₀ x₀ (Nat.zero_le m) hzm, hzms⟩
      · exact ⟨hz0, fun hms ↦ hzm (principalPiece_antitone f U₀ Γ d₀ x₀ (Nat.le_succ m) hms)⟩
    · rintro ⟨hz0, hzms⟩
      by_cases hzm : z ∈ principalPiece f U₀ Γ d₀ x₀ m
      · exact Or.inl ⟨hzm, hzms⟩
      · exact Or.inr ⟨hz0, hzm⟩

public lemma measurableSet_principalAnnulus {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hf : Continuous f) (hU₀ : IsOpen U₀) (hΓ : IsClosed Γ) (k : ℕ) :
    MeasurableSet (principalAnnulus f U₀ Γ d₀ x₀ k) :=
  (isOpen_puzzlePiece _ x₀ hf hU₀ hΓ).measurableSet.diff
    (isOpen_puzzlePiece _ x₀ hf hU₀ hΓ).measurableSet

/-- Finite-sum Grötzsch superadditivity along the principal nest:
for any curve family `Γ` on `Y_0 \ Y_n` and subfamilies `Γ_k ⊆ Γ` on each principal
annulus `A_k = Y_k \ Y_{k+1}` (`k < n`),
`∑_{k < n} curveModulus A_k (Γ_k k) ≤ curveModulus (Y_0 \ Y_n) Γ`. -/
public theorem grotzsch_principalNest_sum {f : ℂ → ℂ} {U₀ Γ_cut : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hf : Continuous f) (hU₀ : IsOpen U₀) (hΓ : IsClosed Γ_cut)
    (n : ℕ) (Γ : Set (ℝ → ℂ)) (Γk : ℕ → Set (ℝ → ℂ))
    (hΓsub : ∀ k < n, Γk k ⊆ Γ) :
    ∑ k ∈ Finset.range n, curveModulus (principalAnnulus f U₀ Γ_cut d₀ x₀ k) (Γk k) ≤
      curveModulus (principalPiece f U₀ Γ_cut d₀ x₀ 0 \ principalPiece f U₀ Γ_cut d₀ x₀ n) Γ := by
  let A := principalAnnulus f U₀ Γ_cut d₀ x₀
  have hmeas : ∀ k, MeasurableSet (A k) := measurableSet_principalAnnulus hf hU₀ hΓ
  have hdisj : Pairwise (Disjoint on A) := principalAnnulus_pairwise_disjoint f U₀ Γ_cut d₀ x₀
  have hsum : ∀ m ≤ n,
      ∑ k ∈ Finset.range m, curveModulus (A k) (Γk k) ≤
        curveModulus (⋃ k ∈ Finset.range m, A k) Γ := by
    intro m hm
    induction m with
    | zero =>
      simp
    | succ r ih =>
      have hrange : (⋃ k ∈ Finset.range (r + 1), A k) =
          A r ∪ ⋃ k ∈ Finset.range r, A k := by
        rw [Finset.range_add_one]
        simp
      rw [Finset.sum_range_succ, hrange]
      have hdisj_r : Disjoint (⋃ k ∈ Finset.range r, A k) (A r) := by
        rw [Set.disjoint_iUnion_left]
        intro k
        rw [Set.disjoint_iUnion_left]
        intro hk
        exact hdisj (ne_of_lt (Finset.mem_range.mp hk))
      have hstep := grotzsch_add
        (A := A r ∪ ⋃ k ∈ Finset.range r, A k)
        (A₁ := ⋃ k ∈ Finset.range r, A k)
        (A₂ := A r)
        (Γ := Γ) (Γ₁ := Γ) (Γ₂ := Γk r)
        subset_union_right subset_union_left (hmeas r) hdisj_r
        Subset.rfl (hΓsub r (by omega))
      exact le_trans (add_le_add_left (ih (by omega)) _) hstep
  rw [← biUnion_principalAnnulus]
  exact hsum n le_rfl

/-! ### Concrete Yoccoz principal nest specializations -/

/-- Principal nest depth sequence for concrete Yoccoz puzzle pieces around `0`. -/
@[expose] public def yoccozPrincipalDepth (c : ℂ) (angles : Finset ℂ) (R : ℝ) (d₀ : ℕ) : ℕ → ℕ :=
  principalDepth (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0

/-- `k`-th concrete Yoccoz principal nest piece around `0`. -/
@[expose] public def yoccozPrincipalPiece (c : ℂ) (angles : Finset ℂ) (R : ℝ) (d₀ : ℕ) (k : ℕ) :
    Set ℂ :=
  principalPiece (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k

/-- First return time of `0` to the `k`-th concrete Yoccoz principal nest piece. -/
@[expose] public def yoccozPrincipalReturnTime (c : ℂ) (angles : Finset ℂ) (R : ℝ) (d₀ : ℕ)
    (k : ℕ) : ℕ :=
  principalReturnTime (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k

/-- `k`-th concrete Yoccoz principal annulus `Y_k \ Y_{k+1}`. -/
@[expose] public def yoccozPrincipalAnnulus (c : ℂ) (angles : Finset ℂ) (R : ℝ) (d₀ : ℕ) (k : ℕ) :
    Set ℂ :=
  principalAnnulus (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k

public lemma isOpen_yoccozPrincipalPiece {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) (d₀ k : ℕ) :
    IsOpen (yoccozPrincipalPiece c angles R d₀ k) :=
  isOpen_yoccozPiece h hang R _ 0

public lemma isBounded_yoccozPrincipalPiece (c : ℂ) (angles : Finset ℂ) (R : ℝ) (d₀ k : ℕ) :
    Bornology.IsBounded (yoccozPrincipalPiece c angles R d₀ k) :=
  isBounded_yoccozPiece c angles R _ 0

public lemma volume_yoccozPrincipalPiece_ne_top (c : ℂ) (angles : Finset ℂ) (R : ℝ) (d₀ k : ℕ) :
    volume (yoccozPrincipalPiece c angles R d₀ k) ≠ ⊤ :=
  volume_yoccozPiece_ne_top c angles R _ 0

/-- Exact first-return iterate mapping along the concrete Yoccoz principal nest:
`(quad c)^[r_k]` maps `Y_{k+1}` into `Y_k` whenever `0` stays in the depth-`d_{k+1}` cut
and `0` returns to `Y_k`. -/
public theorem mapsTo_iterate_yoccozPrincipalPiece {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)))
    (hrec : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k)) :
    MapsTo ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k])
      (yoccozPrincipalPiece c angles R d₀ (k + 1))
      (yoccozPrincipalPiece c angles R d₀ k) := by
  have hle : yoccozPrincipalReturnTime c angles R d₀ k ≤
      yoccozPrincipalDepth c angles R d₀ (k + 1) :=
    Nat.le_add_left _ _
  have hsub : yoccozPrincipalDepth c angles R d₀ (k + 1) -
      yoccozPrincipalReturnTime c angles R d₀ k =
      yoccozPrincipalDepth c angles R d₀ k :=
    Nat.add_sub_cancel _ _
  have hmap := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) hle hcut
  rw [hsub] at hmap
  have hret_mem : ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0) ∈
      yoccozPrincipalPiece c angles R d₀ k :=
    firstReturn_mem hrec
  have heq : yoccozPiece c angles R (yoccozPrincipalDepth c angles R d₀ k)
        ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0) =
      yoccozPrincipalPiece c angles R d₀ k :=
    (connectedComponentIn_eq hret_mem).symm
  rw [heq] at hmap
  exact hmap

/-- If the concrete Yoccoz principal nest pieces satisfy an exponential volume decay
`volume (Y_k) ≤ ENNReal.ofReal (exp (-2 * m k)) * volume (Y_0)` with `m k → +∞`
(e.g. from linear modulus growth across infinitely many non-central cascades), then
the intersection `⋂ k, Y_k` has planar Lebesgue measure zero. -/
public theorem volume_iInter_yoccozPrincipalPiece_eq_zero {c : ℂ} {angles : Finset ℂ}
    {R : ℝ} {d₀ : ℕ} {m : ℕ → ℝ}
    (hm : Tendsto m atTop atTop)
    (hbound : ∀ k, volume (yoccozPrincipalPiece c angles R d₀ k) ≤
      ENNReal.ofReal (Real.exp (-2 * m k)) * volume (yoccozPrincipalPiece c angles R d₀ 0)) :
    volume (⋂ k, yoccozPrincipalPiece c angles R d₀ k) = 0 := by
  have hfin : volume (yoccozPrincipalPiece c angles R d₀ 0) ≠ ⊤ :=
    volume_yoccozPrincipalPiece_ne_top c angles R d₀ 0
  have hle : ∀ k, volume (⋂ j, yoccozPrincipalPiece c angles R d₀ j) ≤
      ENNReal.ofReal (Real.exp (-2 * m k)) * volume (yoccozPrincipalPiece c angles R d₀ 0) :=
    fun k ↦ le_trans (measure_mono (iInter_subset _ k)) (hbound k)
  have hto0 : Tendsto (fun k ↦ ENNReal.ofReal (Real.exp (-2 * m k)) *
      volume (yoccozPrincipalPiece c angles R d₀ 0)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun k ↦ -2 * m k) atTop atBot := by
      have h2 : Tendsto (fun k ↦ (2 : ℝ) * m k) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hm
      have hneg' : Tendsto (fun k ↦ -((2 : ℝ) * m k)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp h2
      simpa [neg_mul] using hneg'
    have hexp : Tendsto (fun k ↦ Real.exp (-2 * m k)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hof : Tendsto (fun k ↦ ENNReal.ofReal (Real.exp (-2 * m k))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hexp
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hof (Or.inr hfin)
  exact le_antisymm (ge_of_tendsto' hto0 hle) zero_le

end
end MandelbrotArea.Periods.Parapuzzle
