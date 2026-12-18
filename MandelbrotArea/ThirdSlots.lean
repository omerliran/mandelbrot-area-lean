module

public import MandelbrotArea.ThirdSieve
public import MandelbrotArea.ReciprocalPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Restriction to the denominator coordinate divisible by three

All code witnesses have b + 1 a power of four. Thus b may be
replaced by 3b. No witness multiplicity or weight is changed.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.CubicTwist
noncomputable section

open OddKernel

open PolynomialGrid

variable {ι : Type} [DecidableEq ι]
variable {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

@[expose] public def stretch (i : ι) (x : ι → ℕ) (j : ι) :=
  if j=i then 3*x j else x j

public lemma stretch_inj (i : ι) : Injective (stretch i) := by
  intro x y h
  funext j
  have u := congrFun h j
  by_cases b : j=i <;> simp [stretch,b] at u ⊢ <;> exact u

public lemma stretch_range {x : ι → ℕ} (h : x i % 3 = 0) : x ∈ range (stretch i) := by
  refine ⟨fun j ↦ if j=i then x j / 3 else x j,?_⟩
  funext j
  by_cases u : j=i
  · subst j
    simp only [stretch,↓reduceIte]
    omega
  · simp [stretch,u]

@[expose] public def code (p : MvPolynomial ι ℤ) := 3*p

omit [DecidableEq ι] in
public lemma scale (p : MvPolynomial ι ℤ) (x : ι → ℕ) :
    evalZ (code p) x = 3*evalZ p x := by simp [evalZ,code]

omit [DecidableEq ι] in
public lemma scaled (h : HasSum (PolynomialGrid.weight p i) S) : HasSum (PolynomialGrid.weight (code p) i) S := by
  exact h.congr_fun fun x ↦ by simp [PolynomialGrid.weight,scale]

public theorem third_slots (h : HasSum (PolynomialGrid.weight p i) S)
    (u : ∀ x, evalZ p x = 0 → x i % 3 = 0) :
    HasSum (PolynomialGrid.weight (code p) i ∘ stretch i) S := by
  refine ((stretch_inj i).hasSum_iff ?_).mpr (scaled h)
  intro x hx
  have t : evalZ p x ≠ 0 := fun e ↦ hx (stretch_range (u x e))
  simp [PolynomialGrid.weight,scale,t]

public lemma power_mod (n : ℕ) : 4^n % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ,Nat.mul_mod,ih]

public lemma supported {d : ℕ → ℕ} {m : ℕ} {q : MvPolynomial (Fin 3 ⊕ Fin m) ℤ}
    (g : Codes q d) (x : Fin 3 ⊕ Fin m → ℕ) (e : evalZ q x = 0) :
    x (.inl 2) % 3 = 0 := by
  obtain ⟨⟨y,z⟩,rfl⟩ := (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin m) ℕ).symm.surjective x
  have t := ((g y).1.mpr ⟨z,e⟩).2
  change y 2 % 3 = 0
  have := power_mod (y 0+1)
  omega

end
end MandelbrotArea.CubicTwist
