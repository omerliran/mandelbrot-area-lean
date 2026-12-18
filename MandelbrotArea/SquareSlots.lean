module

public import MandelbrotArea.LatticeWeights
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Restricting the denominator to perfect squares

Each valid denominator is 4^(n+1), so substituting y²+2y for
the old coordinate preserves the zero set with multiplicity one.
It turns the weight into an inverse square.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open PolynomialGrid MvPolynomial
variable {ι : Type} [DecidableEq ι]
variable {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

@[expose] public def square (i : ι) (x : ι → ℕ) (j : ι) :=
  if j=i then (x j)^2+2*(x j) else x j

public lemma sq_id (i : ι) (x : ι → ℕ) : square i x i + 1 = (x i+1)^2 := by
  rw [square,ite_eq_left rfl]
  ring

public lemma sq_inj (i : ι) : Injective (square i) := by
  intro x y h
  funext j
  by_cases t : j=i
  · subst j
    have a := (sq_id i x).symm.trans ((congrArg (·+1) (congrFun h i)).trans (sq_id i y))
    nlinarith only [a]
  · simpa [square,t] using congrFun h j

@[expose] public def Supported (p : MvPolynomial ι ℤ) (i : ι) :=
  ∀ x, evalZ p x = 0 → ∃ n : ℕ, x i + 1 = (n+1)^2

omit [DecidableEq ι] in
public lemma supported {d : ℕ → ℕ} {m : ℕ} {q : MvPolynomial (Fin 3 ⊕ Fin m) ℤ}
    (g : Codes q d) : Supported q (.inl 2) := by
  intro x e
  obtain ⟨⟨y,w⟩,rfl⟩ := (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin m) ℕ).symm.surjective x
  refine ⟨2^(y 0+1)-1,?_⟩
  change y 2+1 = _
  have h : 0 < 2^(y 0+1) := by positivity
  rw [((g y).1.mpr ⟨w,e⟩).2,Nat.sub_add_cancel h,← pow_mul,mul_comm, pow_mul]
  rfl

public theorem square_sum (h : HasSum (PolynomialGrid.weight p i) S)
    (v : Supported p i) : HasSum (PolynomialGrid.weight p i ∘ square i) S := by
  refine ((sq_inj i).hasSum_iff ?_).mpr h
  intro x hx
  refine ite_eq_right fun a ↦ hx ?_
  obtain ⟨n,e⟩ := v _ a
  refine ⟨fun j ↦ if j=i then n else x j,?_⟩
  funext j
  by_cases t : j=i
  · subst j
    simp only [square,↓reduceIte]
    nlinarith only [e]
  · simp [square,t]

@[expose] public def squared (p : MvPolynomial ι ℤ) (i : ι) : MvPolynomial ι ℤ :=
  bind₁ (fun j ↦ if j=i then (X j)^2+2*X j else X j) p

public theorem at_square (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) :
    evalZ (squared p i) x = evalZ p (square i x) := by
  rw [evalZ,evalZ,squared,← aeval_eq_eval,aeval_bind₁,← aeval_eq_eval]
  suffices e : (fun j ↦ aeval (fun k ↦ (x k:ℤ))
      (if j=i then (X j)^2+2*X j else X j : MvPolynomial ι ℤ)) =
      fun j ↦ (square i x j:ℤ) by rw [e]
  funext j
  by_cases h : j=i <;> simp [h,square]

end
end MandelbrotArea.OrdinaryZeta
