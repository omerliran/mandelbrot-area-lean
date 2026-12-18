module

public import MandelbrotArea.OrdinaryBlocks
public import MandelbrotArea.SquareSlots
public import MandelbrotArea.TranslationCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An untwisted positive polynomial on the natural lattice

Every admissible integer test gives one integral polynomial in
ten more variables. The extra coordinates run over the same
nonnegative integers as all the original coordinates.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open MvPolynomial PolynomialGrid
variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[expose] public def split : ((ι ⊕ Fin 10) → ℕ) ≃ (ι → ℕ) × Ten :=
  (Equiv.sumArrowEquivProdArrow ι (Fin 10) ℕ).trans ((Equiv.refl _).prodCongr extra)

@[expose] public def body (i : ι) (x : ι → ℕ) : ℤ := ((x i:ℤ)+1)^2

@[expose] public def rest (i : ι) (x : ι → ℕ) : ℤ :=
  ∏ j ∈ Finset.univ.erase i, ((x j:ℤ)+1)

@[expose] public def poly (p : MvPolynomial ι ℤ) (i : ι) : MvPolynomial (ι ⊕ Fin 10) ℤ :=
  ten (rename Sum.inl (squared p i)) ((X (Sum.inl i)+1)^2)
    (∏ j ∈ Finset.univ.erase i, (X (Sum.inl j)+1)) (fun k ↦ X (Sum.inr k))

variable (p : MvPolynomial ι ℤ) (i : ι)

omit [Fintype ι] [DecidableEq ι] in
public lemma body_pos (x : ι → ℕ) : 0 < body i x := by unfold body; positivity

public lemma rest_pos (x : ι → ℕ) : 0 < rest i x := Finset.prod_pos fun _ _ ↦ by positivity

public lemma evaluate_point (x : ι → ℕ) (q : Ten) :
    (evalZ (poly p i) (split.symm (x,q)):ℝ) =
      output (evalZ p (square i x)) (body i x) (rest i x) q := by
  have a (j : ι) : split.symm (x,q) (.inl j) = x j := rfl
  have b (k : Fin 10) : split.symm (x,q) (.inr k) = extra.symm q k := rfl
  rw [← ten_value,← at_square]
  simp only [evalZ,poly,map_ten,eval_rename,eval_prod,map_add,map_one,map_pow,eval_X,
    comp_def,a,b,body,rest]

public theorem positive (u : ι ⊕ Fin 10 → ℕ) : 1 ≤ evalZ (poly p i) u := by
  obtain ⟨⟨x,q⟩,rfl⟩ := split.symm.surjective u
  have a : (0:ℝ) < evalZ (poly p i) (split.symm (x,q)) := by
    rw [evaluate_point]
    exact output_pos (body_pos i x) (rest_pos i x) _ _
  have l : (0:ℤ) < evalZ (poly p i) (split.symm (x,q)) := by exact_mod_cast a
  omega

public lemma volume_product (x : ι → ℕ) :
    (body i x:ℝ) * (3*(rest i x:ℝ)^2) = 3*volumeFactor x := by
  rw [body,rest,volumeFactor,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  push_cast
  rw [← Finset.prod_pow]
  ring

public lemma row_sum (x : ι → ℕ) :
    HasSum (fun q ↦ coefficient (poly p i) (split.symm (x,q)))
      (scale * (1/volumeFactor x / 3 + PolynomialGrid.weight p i (square i x))) := by
  simp only [coefficient,evaluate_point]
  convert selector (body_pos i x) (rest_pos i x) (evalZ p (square i x)) using 1
  have h : (square i x i:ℝ) + 1 = body i x := by
    unfold body
    push_cast
    exact_mod_cast sq_id i x
  rw [volume_product,div_div,mul_comm (volumeFactor x),PolynomialGrid.weight,h]

end
end MandelbrotArea.OrdinaryZeta
