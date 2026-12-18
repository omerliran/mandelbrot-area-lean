module

public import MandelbrotArea.ArithmeticGraph
public import MandelbrotArea.AreaIncrements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Weighted sums on an integer polynomial zero set

The three visible coordinates are the mesh n, a slot j below the
number of new squares at that mesh, and the denominator minus one.
There is exactly one tuple of auxiliary coordinates per valid triple.
-/

open Filter Function OAI.SingleFold OAI.SingleFold.Compiler
open scoped Topology Real

namespace MandelbrotArea.PolynomialGrid
noncomputable section

open MvPolynomial ArithmeticTerm

/-- The algebraic datum for one sequence of increments. -/
@[expose] public def Slots (d : ℕ → ℕ) (x : Fin 3 → ℕ) :=
  x 1 < d (x 0) ∧ x 2 + 1 = 4^(x 0+1)

/-- Lift n, j and the denominator through a unique polynomial witness. -/
public theorem slots {d : ℕ → ℕ} (h : Formula d) : SF (Slots d) := by
  have a := graph (0 : Fin 3) h
  have b := graph (0 : Fin 3) ((Formula.const 4).pow (.add .input (.const 1)))
  exact ((ScalarSF.proj 1).lt a).and (((ScalarSF.proj 2).add (.const 1)).eq b)

@[expose] public def evalZ {ι : Type} (p : MvPolynomial ι ℤ) (x : ι → ℕ) :=
  p.eval fun i ↦ (x i : ℤ)

@[expose] public def weight {ι : Type} (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) : ℝ :=
  if evalZ p x = 0 then 1 / ((x i:ℝ) + 1) else 0

public theorem nonneg_product {α β : Type} {f : α × β → ℝ} {g : α → ℝ} {r : ℝ}
    (p : 0 ≤ f) (a : ∀ x, HasSum (fun y ↦ f (x,y)) (g x))
    (b : HasSum g r) : HasSum f r := by
  have e : (fun x ↦ ∑' y, f (x,y)) = g := funext fun x ↦ (a x).tsum_eq
  have s : Summable f := (summable_prod_of_nonneg p).mpr
    ⟨fun x ↦ (a x).summable, e.symm ▸ b.summable⟩
  have m := s.tsum_prod
  change ∑' u, f u = ∑' x, (fun x ↦ ∑' y, f (x,y)) x at m
  rw [e,b.tsum_eq] at m
  exact m ▸ s.hasSum

private def triple : (ℕ × ℕ × ℕ) ≃ (Fin 3 → ℕ) where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun f := (f 0,f 1,f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

private lemma triple_sum {d : ℕ → ℕ} {S : ℝ} (h : HasSum (jump d) S) :
    HasSum (fun x : Fin 3 → ℕ ↦
      if x 1 < d (x 0) ∧ x 2 + 1 = 4^(x 0+1) then 1 / ((x 2:ℝ)+1) else 0) S := by
  rw [← triple.hasSum_iff]
  refine nonneg_product ?_ ?_ h
  · intro x
    simp only [comp_apply,Pi.zero_apply]
    split <;> positivity
  intro n
  let f (j : ℕ) : ℝ := if j < d n then 1/4^(n+1) else 0
  have a : HasSum f (jump d n) := by
    have l : HasSum f (∑ j ∈ Finset.range (d n), f j) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ ite_eq_right (by simpa using hj)
    have e : (∑ j ∈ Finset.range (d n), f j) = jump d n := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1:ℝ)/4^(n+1))
        (fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj))]
      simp [jump,div_eq_mul_inv]
    exact e ▸ l
  refine nonneg_product ?_ ?_ a
  · intro x
    simp only [comp_apply,Pi.zero_apply]
    split <;> positivity
  intro j
  refine (hasSum_ite_eq (4^(n+1)-1 : ℕ) (f j)).congr_fun ?_
  intro k
  change (if j < d n ∧ k+1 = 4^(n+1) then 1/((k:ℝ)+1) else 0) = _
  have p : 0 < 4^(n+1) := by positivity
  by_cases e : k+1=4^(n+1)
  · have r : (k:ℝ)+1=4^(n+1) := by exact_mod_cast e
    rw [ite_eq_left (show k=4^(n+1)-1 by omega)]
    simp [f,e,r]
  · simp [e,show k≠4^(n+1)-1 by omega]

@[expose] public def Codes {m : ℕ} (p : MvPolynomial (Fin 3 ⊕ Fin m) ℤ)
    (d : ℕ → ℕ) : Prop :=
  ∀ x, (Slots d x ↔ ∃ w, evalZ p (Sum.elim x w) = 0) ∧
    ∀ v w, evalZ p (Sum.elim x v) = 0 → evalZ p (Sum.elim x w) = 0 → v = w

public theorem exists_code {d : ℕ → ℕ} (g : Formula d) :
    ∃ m, ∃ p : MvPolynomial (Fin 3 ⊕ Fin m) ℤ, Codes p d := by
  obtain ⟨r⟩ := slots g
  obtain ⟨m,_,p,h,u⟩ := export_polynomial r
  have e (x : Fin 3 → ℕ) (w : Fin m → ℕ) : evalZ p (Sum.elim x w) =
      p.eval (Sum.elim (fun i ↦ (x i:ℤ)) (fun i ↦ (w i:ℤ))) := by
    unfold evalZ
    apply congrArg (fun g ↦ MvPolynomial.eval g p)
    funext i
    cases i <;> rfl
  refine ⟨m,p,?_⟩
  unfold Codes
  simp_rw [e]
  exact fun x ↦ ⟨h x,u x⟩

public theorem weighted {d : ℕ → ℕ} {m : ℕ} {p : MvPolynomial (Fin 3 ⊕ Fin m) ℤ}
    {S : ℝ} (g : Codes p d) (h : HasSum (jump d) S) :
    HasSum (weight p (.inl 2)) S := by
  classical
  rw [← (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin m) ℕ).symm.hasSum_iff]
  refine nonneg_product ?_ ?_ (triple_sum h)
  · intro x
    simp only [weight,comp_apply,Pi.zero_apply]
    split <;> positivity
  intro x
  change HasSum (fun w ↦ if evalZ p (Sum.elim x w) = 0 then 1/((x 2:ℝ)+1) else 0) _
  split_ifs with b
  · obtain ⟨w,hw⟩ := (g x).1.mp b
    refine (hasSum_ite_eq w (1/((x 2:ℝ)+1))).congr_fun fun v ↦ ?_
    simp only [show evalZ p (Sum.elim x v) = 0 ↔ v=w from
      ⟨fun hv ↦ (g x).2 v w hv hw,fun e ↦ e.symm ▸ hw⟩]
  · refine hasSum_zero.congr_fun ?_
    intro v
    exact ite_eq_right fun e ↦ b ((g x).1.mpr ⟨v,e⟩)

end
end MandelbrotArea.PolynomialGrid
