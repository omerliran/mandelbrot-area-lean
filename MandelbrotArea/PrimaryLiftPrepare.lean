module

public import MandelbrotArea.PrimaryLiftMarked
public import MandelbrotArea.PrimaryLiftClip
import MandelbrotArea.PrimaryLiftSame
import MandelbrotArea.PrimaryLiftLabel
import MandelbrotArea.PrimaryLiftNested
import MandelbrotArea.PrimaryLiftClear
import MandelbrotArea.PrimaryLiftEnds

/-!
# Preparing a horizontal path

Clear the compact middle from the primary cores one at a time.
The deformations fix all the marks and preserve the two initial tail
constraints, including when both ends of the path have the same label.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i j : ℕ} {c x : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {γ η : C(I,ℂ)} {t u : I}

private lemma Tower.same_piece (h : Tower b m c ψ φ s G) (p : i ≤ m) (q : j ≤ m)
    (a : x ∈ piece m c ψ φ s G i 0) (d : x ∈ piece m c ψ φ s G j 0) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (disjoint_left.mp (h.legs.piece_disjoint h.full.base l q s 0 0) a d).elim
  · exact l
  exact (disjoint_left.mp (h.legs.piece_disjoint h.full.base l p s 0 0) d a).elim

/-- A deformation in one disk cannot move a point into another disk,
nor can it change the marked homotopy class. -/
private lemma Tower.clear_step (h : Tower b m c ψ φ s G) (p : i ≤ m)
    (v : Horizontal (labels m c) γ) (a : Tails m c ψ φ s G γ t u (fun _ ↦ 0))
    (old : ∀ j < i, ∀ y, γ (clip t u y) ∉ core m c ψ φ s G j)
    (F : I × ℂ → ℂ) (f : Continuous F) (start : ∀ z, F (0,z) = z)
    (gone : ∀ y, F (1,γ (clip t u y)) ∉ core m c ψ φ s G i)
    (inside : ∀ r, (∀ z ∈ interior (piece m c ψ φ s G i 0),
      F (r,z) ∈ interior (piece m c ψ φ s G i 0)) ∧
      F (r,(quad c)^[i] 0) = (quad c)^[i] 0 ∧
      (∀ z ∈ interior (piece m c ψ φ s G i 0), F (r,z) = (quad c)^[i] 0 → z = (quad c)^[i] 0) ∧
      ∀ z ∉ interior (piece m c ψ φ s G i 0), F (r,z) = z) :
    ∃ η, Same (labels m c) γ η ∧ Tails m c ψ φ s G η t u (fun _ ↦ 0) ∧
      ∀ j < i+1, ∀ y, η (clip t u y) ∉ core m c ψ φ s G j := by
  have label {z : ℂ} (l : z ∈ labels m c) (d : z ∈ interior (piece m c ψ φ s G i 0)) :
      z = (quad c)^[i] 0 := by
    obtain ⟨j,q,rfl⟩ := l
    rw [h.same_piece q p (interior_subset (h.marked q 0)) (interior_subset d)]
  have fixed (r : I) (z : ℂ) (l : z ∈ labels m c ∨ F (r,z) ∈ labels m c) : F (r,z) = z := by
    by_cases d : z ∈ interior (piece m c ψ φ s G i 0)
    · have e : z = (quad c)^[i] 0 := l.elim (fun w ↦ label w d)
        (fun w ↦ (inside r).2.2.1 _ d (label w ((inside r).1 _ d)))
      rw [e,(inside r).2.1]
    exact (inside r).2.2.2 _ d
  let η : C(I,ℂ) := ⟨fun y ↦ F (1,γ y),f.comp (continuous_const.prodMk γ.continuous)⟩
  have same : Same (labels m c) γ η := by
    refine same_square (fun z ↦ F (z.1,γ z.2))
      (f.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))
      (fun y ↦ start _) (fun _ ↦ rfl) (fun r ↦ fixed r _ (Or.inl v.1))
      (fun r ↦ fixed r _ (Or.inl v.2.1)) ?_
    intro z l r e
    rw [fixed z.1 _ (Or.inr e)] at e
    exact v.2.2.2.2 _ l r e
  have keep (j : ℕ) (q : j ≤ m) {y : I} (mem : γ y ∈ piece m c ψ φ s G j 0) :
      η y ∈ piece m c ψ φ s G j 0 := by
    change F (1,γ y) ∈ _
    by_cases d : γ y ∈ interior (piece m c ψ φ s G i 0)
    · rw [h.same_piece q p mem (interior_subset d)]
      exact interior_subset ((inside 1).1 _ d)
    rwa [(inside 1).2.2.2 _ d]
  refine ⟨η,same,⟨?_,?_⟩,?_⟩
  · exact fun j q e _ d ↦ keep j q (a.left j q (same.zero.symm.trans e) d)
  · exact fun j q e _ d ↦ keep j q (a.right j q (same.one.symm.trans e) d)
  intro j l y
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
  · exact gone y
  change F (1,γ (clip t u y)) ∉ _
  by_cases d : γ (clip t u y) ∈ interior (piece m c ψ φ s G i 0)
  · exact fun e ↦ lt.ne (h.same_piece (lt.le.trans p) p
      (interior_subset (h.inside (lt.le.trans p) 0 e)) (interior_subset ((inside 1).1 _ d)))
  rw [(inside 1).2.2.2 _ d]
  exact old _ lt y

/-- Clear the clipped path residue by residue, keeping both tails and
the class of the entire path throughout. -/
public theorem Tower.ready (h : Tower b m c ψ φ s G) (v : Horizontal (labels m c) γ) :
    ∃ η t u, Same (labels m c) γ η ∧ Ready m c ψ φ s G η t u := by
  obtain ⟨t,u,tp,order,uq,tails⟩ := h.ends v
  have clear (n : ℕ) (hn : n ≤ m+1) :
      ∃ η, Same (labels m c) γ η ∧ Tails m c ψ φ s G η t u (fun _ ↦ 0) ∧
        ∀ j < n, ∀ y, η (clip t u y) ∉ core m c ψ φ s G j := by
    induction n with
    | zero =>
      exact ⟨γ,JoinedIn.refl v.2.2,tails,fun _ l ↦ (Nat.not_lt_zero _ l).elim⟩
    | succ i ih =>
      have p := Nat.le_of_succ_le_succ hn
      obtain ⟨η,eq,k,old⟩ := ih ((Nat.le_succ _).trans hn)
      have w := eq.horizontal v
      obtain ⟨χ,d,e⟩ := h.disk_center p
      have miss : χ 0 ∉ range (η.comp (clip t u)) := by
        rintro ⟨y,ey⟩
        obtain ⟨a,b⟩ := clip_mem order y
        exact w.2.2.2.2 _ (tp.trans_le a).ne' (b.trans_lt uq).ne ⟨i,p,(ey.trans e).symm⟩
      obtain ⟨F,f,start,gone,inside⟩ := clear_disk d (h.core_compact p) (h.inside p 0)
        (isCompact_range (η.comp (clip t u)).continuous) miss
      rw [e] at inside
      obtain ⟨ξ,same,ks,done⟩ := h.clear_step p w k old F f start
        (fun y ↦ gone _ ⟨y,rfl⟩) inside
      exact ⟨ξ,eq.trans same,ks,done⟩
  obtain ⟨η,eq,k,done⟩ := clear (m+1) le_rfl
  refine ⟨η,t,u,eq,order,k,?_⟩
  intro y mem
  obtain ⟨i,q⟩ := mem_iUnion.mp mem
  obtain ⟨p,d⟩ := mem_iUnion.mp q
  exact done i (Nat.lt_succ_of_le p) y d

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
