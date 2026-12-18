module

public import MandelbrotArea.DyadicFibers
public import MandelbrotArea.ZetaAreas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact counts of representations of powers of two

Every new cell at mesh n contributes once at the integer
4^(n+1) times the cost of the form. These are the only powers
of two represented.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section

open PolynomialGrid ArithmeticTerm

namespace Form

variable {d : ℕ → ℕ} (b : Form) (D : Data d)


@[expose] public def exponent (b : Form) (n : ℕ) := 2*(n+1) + b.shift
@[expose] public def site (b : Form) (n : ℕ) := 2^b.exponent n

public lemma site_eq (n : ℕ) : b.site n = 4^(n+1) * b.unitCost := by
  rw [site,exponent,pow_add,pow_mul]
  rfl

public lemma inj : Injective b.site := by
  intro j k h
  have e := Nat.pow_right_injective (by decide : 2 ≤ 2) h
  unfold exponent at e
  omega

@[expose] public def repPoly := b.poly D.p (.inl 2)

public theorem only {m : ℕ} {v : Option (Fin 3 ⊕ Fin D.m) → ℕ}
    (h : v ∈ fiber (b.repPoly D) (2^m)) :
    ∃ x w, v = sections.symm (Sum.elim x w,0) ∧ evalZ D.p (Sum.elim x w) = 0 ∧
      Slots d x ∧ m = b.exponent (x 0) := by
  obtain ⟨⟨u,k⟩,rfl⟩ := sections.symm.surjective v
  obtain ⟨⟨x,w⟩,rfl⟩ := (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin D.m) ℕ).symm.surjective u
  obtain ⟨a,e,f⟩ := (b.fiber_iff D.p (.inl 2) (Sum.elim x w) k m).mp h
  subst k
  have v := (D.spec x).1.mpr ⟨w,a⟩
  refine ⟨x,w,rfl,a,v,Nat.pow_right_injective (by decide : 2 ≤ 2) ?_⟩
  change (x 2+1)*b.unitCost = 2^m at f
  rw [v.2,← b.site_eq] at f
  exact f.symm

public theorem site_fiber (n : ℕ) : (fiber (b.repPoly D) (b.site n)).ncard = d n := by
  let X (j : Fin (d n)) : Fin 3 → ℕ := ![n,(j:ℕ),4^(n+1)-1]
  have u (j : Fin (d n)) : Slots d (X j) := by
    exact ⟨j.isLt,Nat.sub_add_cancel (show 1 ≤ 4^(n+1) by exact Nat.one_le_pow _ 4 (by decide))⟩
  choose W w using fun j ↦ (D.spec (X j)).1.mp (u j)
  let V (j : Fin (d n)) := sections.symm (Sum.elim (X j) (W j),0)
  have s : range V = fiber (b.repPoly D) (b.site n) := by
    ext v
    constructor
    · rintro ⟨j,rfl⟩
      apply (b.fiber_iff D.p (.inl 2) (Sum.elim (X j) (W j)) 0 (b.exponent n)).mpr
      refine ⟨w j,rfl,?_⟩
      change (X j 2 + 1) * b.unitCost = b.site n
      rw [(u j).2,b.site_eq]
      rfl
    · intro h
      obtain ⟨x,t,rfl,e,f,z⟩ := b.only D h
      have a : n = x 0 := b.inj (congrArg (fun m ↦ (2:ℕ)^m) z)
      let j : Fin (d n) := ⟨x 1, a.symm ▸ f.1⟩
      have y : X j = x := by
        funext i
        fin_cases i
        · exact a
        · rfl
        · change 4^(n+1)-1 = x 2
          rw [a,← f.2]
          omega
      have wt := w j
      rw [y] at wt
      have k := (D.spec x).2 _ _ wt e
      exact ⟨j,by dsimp [V]; rw [y,k]⟩
  have t : Injective V := by
    intro i j h
    exact Fin.ext (congrFun (congrArg Prod.fst (sections.symm.injective h)) (.inl 1))
  rw [← s,ncard_range_of_injective t,Nat.card_fin]

public theorem reps_site (n : ℕ) : reps (b.repPoly D) (b.site n) = d n := by
  rw [reps,b.site_fiber]

public lemma off_site {m : ℕ} (h : m ∉ range b.exponent) :
    reps (b.repPoly D) (2^m) = 0 := by
  have e : fiber (b.repPoly D) (2^m) = ∅ := by
    refine eq_empty_of_forall_notMem fun v g ↦ ?_
    obtain ⟨x,_,_,_,_,f⟩ := b.only D g
    exact h ⟨x 0,f.symm⟩
  simp [reps,e]

end Form

end
end MandelbrotArea.PositiveZeta
