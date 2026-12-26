module

public import KB.PhasePrefixGeometry
public import KB.Bounded

/-!
# Lifting phase partitions across a fixed prefix

The root of the physical partition is the full filled Julia set. For
each positive level we translate the pullback of a single shifted bush
along the critical orbit. Skipping shifted level zero keeps the translated
pieces away from contacts between different residues of the prefix.
-/

@[expose] public section
noncomputable section

open Set Function Metric MLC
open scoped Classical

namespace MandelbrotArea.Kurik.Rate
namespace Prefix.Lift

variable {c d : ℂ} {P : ℕ} (L : Lift c d P)

def periods : ℕ → ℕ
  | 0 => 1
  | n+1 => P * L.F.p (n+1)

def pieces : ℕ → ℕ → Set ℂ
  | 0, _ => Prim.fill c
  | n+1, i => L.part (n+1) i

lemma pieces_decay : ∃ h : ℕ, ∀ l ≥ h, ∀ n i,
    diam (L.pieces (n+l) i) ≤ (1/2 : ℝ) * diam (L.pieces n i) := by
  obtain ⟨k,H⟩ := L.translated_decay
  refine ⟨k+1, fun l hl n i => ?_⟩
  cases n with
  | zero =>
    rw [Nat.zero_add]
    cases l with
    | zero => omega
    | succ l =>
      have h := H l (by omega) 1 i
      rw [Nat.add_comm 1 l] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (diam_mono (L.part_fill 1 i) (Tn.fill_compact L.mem_M).isBounded) (by norm_num))
  | succ n =>
    rw [Nat.succ_add]
    have h := H l (by omega) (n+1) i
    rw [Nat.succ_add] at h
    exact h

include L in
theorem phases : Nonempty (Phases c) := by
  obtain ⟨U,_,H⟩ := L.root_step
  obtain ⟨V,_,G⟩ := L.translated_step
  obtain ⟨δ,hδ,S⟩ := L.translated_sep
  obtain ⟨k,Hk⟩ := L.pieces_decay
  let b := max (P * L.F.p 1) L.F.b
  let A := max 1 (max U V)
  refine ⟨{
    p := L.periods
    X := L.pieces
    b := b
    A := A
    δ := δ
    h := k
    start := rfl
    lt := ?_
    dvd := ?_
    bdd := ?_
    congr := ?_
    compact := ?_
    conn := ?_
    size := ?_
    mem := ?_
    image := ?_
    sub := ?_
    pos := hδ
    sep := ?_
    one := le_max_left _ _
    step := ?_
    decay := Hk }⟩
  · intro n
    cases n with
    | zero =>
      have hp : 0 < L.F.p 1 := lt_trans (by rw [L.F.start]; decide) (L.F.lt 0)
      exact L.hp.trans_le (Nat.le_mul_of_pos_right _ hp)
    | succ n => exact Nat.mul_lt_mul_of_pos_left (L.F.lt _) L.pos
  · intro n
    cases n with
    | zero => exact one_dvd _
    | succ n => exact Nat.mul_dvd_mul_left P (L.F.dvd _)
  · intro n
    cases n with
    | zero =>
      change P * L.F.p 1 ≤ b * 1
      rw [Nat.mul_one]
      exact le_max_left _ _
    | succ n =>
      change P * L.F.p (n+1+1) ≤ b * (P * L.F.p (n+1))
      refine (Nat.mul_le_mul_left P (L.F.bdd (n+1))).trans ?_
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_right _ (le_max_right _ _)
  · intro n i j h
    cases n with
    | zero => rfl
    | succ n => exact L.part_congr _ i j h
  · intro n i
    cases n with
    | zero => exact Tn.fill_compact L.mem_M
    | succ n => exact L.part_compact _ _
  · intro n i
    cases n with
    | zero => exact Tn.fill_connected L.mem_M
    | succ n => exact L.part_connected _ _
  · intro n i
    cases n with
    | zero => exact L.root_size
    | succ n => exact L.part_size _ _
  · intro n i
    cases n with
    | zero => exact Prim.fill_iter (w := 0) L.mem_M i
    | succ n => exact L.part_mem _ _
  · intro n i
    cases n with
    | zero => exact Tn.fill_image c
    | succ n => exact L.part_image _ _
  · intro n i
    cases n with
    | zero => exact L.part_fill 1 i
    | succ n => exact L.part_sub (Nat.le_succ _) i
  · intro n i j h
    cases n with
    | zero => exact (h (by change i % 1 = j % 1; simp only [Nat.mod_one])).elim
    | succ n => exact S (n+1) (Nat.succ_pos _) i j h
  · intro n i
    cases n with
    | zero => exact (H i).trans (mul_le_mul_of_nonneg_right
        ((le_max_left U V).trans (le_max_right 1 _)) diam_nonneg)
    | succ n => exact (G (n+1) i).trans (mul_le_mul_of_nonneg_right
        ((le_max_right U V).trans (le_max_right 1 _)) diam_nonneg)

end Prefix.Lift

/-- The pure satellite construction in the shifted dynamical plane. -/
theorem phases_of_fam {K : ℝ} {b : ℕ} {d : ℂ} {n : ℕ → ℕ}
    {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (F : Pt.Fam K b d n t t' ρ y) :
    Nonempty (Phases d) := by
  obtain ⟨start,period,data,⟨δ,hδ,S⟩,⟨A,hA,H⟩,⟨k,hk⟩⟩ := shifted_bush_geometry F
  exact ⟨{
    p := n
    X := Pt.Bs d n
    b := b
    A := A
    δ := δ
    h := k
    start := start
    lt := fun j => (period j).2.1
    dvd := fun j => (period j).1
    bdd := fun j => (period j).2.2
    congr := fun _ _ _ h => Pt.Fam.congr h
    compact := fun j i => (data j i).1
    conn := fun j i => (data j i).2.1
    size := fun j i => (data j i).2.2.1
    mem := fun j i => (data j i).2.2.2.1
    image := fun j i => (data j i).2.2.2.2.1
    sub := fun j i => (data j i).2.2.2.2.2
    pos := hδ
    sep := S
    one := hA
    step := fun j i => H j i i rfl
    decay := hk }⟩

/-- A single physical hybrid carries an arbitrary shifted phase partition
back to the original critical orbit. -/
theorem phases_of_hdat {c d : ℂ} {P : ℕ} {U V N : Set ℂ} {ψ : ℂ → ℂ} {β : ℂ}
    (hp : 1 < P) (D : Tn.HDat c P d U V N ψ β) (G : Phases d) :
    Nonempty (Phases c) :=
  (⟨U,V,N,ψ,β,hp,D,G⟩ : Prefix.Lift c d P).phases

/-- Physical phase partitions after an arbitrary fixed tuning prefix. -/
theorem phases_of_prefix {c d : ℂ} {P : ℕ} {U V N : Set ℂ} {ψ : ℂ → ℂ} {β : ℂ}
    {K : ℝ} {b : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (hp : 1 < P) (D : Tn.HDat c P d U V N ψ β) (F : Pt.Fam K b d n t t' ρ y) :
    Nonempty (Phases c) := by
  obtain ⟨G⟩ := phases_of_fam F
  exact phases_of_hdat hp D G

/-- Bounded contact ratios give the phase geometry in the original
dynamical plane as well as membership in the parameter frontier. -/
theorem phases_of_bounded_contact {c : MLC.M} {Q : ℕ → ℕ} {b : ℕ}
    (hQ : StrictMono Q) (hrep : Fib.AllRep c)
    (hmem : ∀ j, Q j ∈ renPeriods c)
    (htouch : ∀ j, ∃ x ∈ Tun.Kn c (Q (j+1)), (f c)^[Q j] x = x)
    (hbd : ∀ j, Q (j+1) ≤ b * Q j) :
    Nonempty (Phases c) ∧ (c : ℂ) ∈ frontier MLC.M := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,_,D⟩,_,_,_,hc,_,_,⟨_,_,_,_,_,F⟩⟩ :=
    bounded_contact_family hQ hrep hmem htouch hbd
  exact ⟨phases_of_prefix (hmem 0).1 D F,hc⟩

end MandelbrotArea.Kurik.Rate
