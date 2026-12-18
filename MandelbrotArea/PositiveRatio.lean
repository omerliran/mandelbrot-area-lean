module

public import MandelbrotArea.TranslationCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two integer polynomials that are strictly positive on the orthant

The denominator grows at least as quickly as the product of
the squares of all incremented coordinates. Neither polynomial
requires a sign condition on the input polynomial.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.HeightZeta
noncomputable section

open PositiveZeta PolynomialGrid

open MvPolynomial
variable {ι : Type} [Fintype ι]


@[expose] public def Q (p : MvPolynomial ι ℤ) (i : ι) : MvPolynomial (Option ι) ℤ :=
  let v := ∏ j : ι, (X (some j) + 1)^2
  let b := X (some i)+1
  let y := 2*X none + 1
  let t := 2*rename some p
  b*(y^2+1+t^2) + v*(1+t^2)*(y^2-1+t^2)

@[expose] public def P (p : MvPolynomial ι ℤ) (i : ι) : MvPolynomial (Option ι) ℤ :=
  let v := ∏ j : ι, (X (some j) + 1)^2
  let b := X (some i)+1
  let y := 2*X none + 1
  let t := 2*rename some p
  v * (b + t^2*v) * (((y-t)^2+1)*((y+t)^2+1))

public lemma orthant_Q (p : MvPolynomial ι ℤ) (i : ι)
    (x : Option ι → ℝ) (m : ∀ j, 0 ≤ x j) : 2 ≤ aeval x (Q p i) := by
  simp only [Q,map_mul,map_add,map_one,map_pow,map_sub,map_ofNat,aeval_X,map_prod]
  have h : 1 ≤ (2*x none+1)^2 := by nlinarith [m none]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg
    (mul_nonneg (Finset.prod_nonneg (fun _ _ ↦ sq_nonneg _)) (by positivity))
      (add_nonneg (sub_nonneg.mpr h) (sq_nonneg _)))
  exact le_trans (by linarith [sq_nonneg (2 * aeval x (rename some p))])
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (m _)))

private lemma product_bound {y t : ℝ} :
    4 * y^2 ≤ ((y-t)^2+1)*((y+t)^2+1) := by
  linarith only [sq_nonneg (y^2-t^2-1)]

public theorem orthant_P (p : MvPolynomial ι ℤ) (i : ι)
    (x : Option ι → ℝ) (m : ∀ j, 0 ≤ x j) :
    4 * ∏ j, (x j+1)^2 ≤ aeval x (P p i) := by
  simp only [P,map_mul,map_add,map_one,map_pow,map_sub,map_ofNat,aeval_X,map_prod]
  have a := m none
  have d := m (some i)
  have v : 0 ≤ ∏ j : ι, (x (some j)+1)^2 := Finset.prod_nonneg (fun _ _ ↦ sq_nonneg _)
  rw [Fintype.prod_option,← mul_assoc,mul_comm _ (∏ j : ι, (x (some j)+1)^2)]
  refine mul_le_mul (le_mul_of_one_le_right v ?_) ?_ (by positivity) (by positivity)
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (m _)) (by positivity)
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith : x none+1 ≤ 2*x none+1) 2) (by norm_num)) product_bound

omit [Fintype ι] in
public lemma at_lattice (q : MvPolynomial ι ℤ) (x : ι → ℕ) :
    (evalZ q x:ℝ) = aeval (fun j ↦ (x j:ℝ)) q := by
  change algebraMap ℤ ℝ (eval₂ (RingHom.id ℤ) (fun j ↦ (x j:ℤ)) q) = _
  rw [hom_eval₂,aeval_def]
  simp

public theorem positive (p : MvPolynomial ι ℤ) (i : ι) (x : Option ι → ℕ) :
    2 ≤ (evalZ (Q p i) x:ℝ) ∧ 4 * volumeFactor x ≤ (evalZ (P p i) x:ℝ) := by
  rw [at_lattice,at_lattice]
  exact ⟨orthant_Q _ _ _ (by intro; positivity),orthant_P _ _ _ (by intro; positivity)⟩

end
end MandelbrotArea.HeightZeta
