module

public import MandelbrotArea.TranslationMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Closed value of the correction in any finite dimension
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.HeightZeta
noncomputable section

open PositiveZeta PolynomialGrid


public theorem volume_mass (ι : Type) [hι : Fintype ι] :
    HasSum (fun x : ι → ℕ ↦ 1 / volumeFactor x) ((π^2/6)^Fintype.card ι) := by
  refine Fintype.induction_empty_option (P := fun α [Fintype α] ↦
    HasSum (fun x : α → ℕ ↦ 1 / volumeFactor x) ((π^2/6)^Fintype.card α)) ?_ ?_ ?_ ι
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    rw [← (Equiv.arrowCongr e (Equiv.refl ℕ)).hasSum_iff,← Fintype.card_congr e]
    refine h.congr_fun ?_
    intro x
    simp only [comp_apply,volumeFactor]
    congr 1
    symm
    exact Fintype.prod_equiv e _ _ fun i ↦ by simp
  · simp [volumeFactor]
  · intro α _ a
    let e : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd
    rw [← e.symm.hasSum_iff,Fintype.card_option,pow_succ']
    have o : HasSum (fun k : ℕ ↦ 1 / ((k:ℝ)+1)^2) (π^2/6) := by
      simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    refine nonneg_product (fun x ↦ one_div_nonneg.mpr (volumeFactor_pos _).le)
      (fun k ↦ ?_) (o.mul_right _)
    refine (a.mul_left (1/((k:ℝ)+1)^2)).congr_fun fun x ↦ ?_
    rw [comp_apply,volumeFactor,volumeFactor,Fintype.prod_option,one_div_mul_one_div]
    rfl

@[expose] public def correction (d : ℕ) : ℝ := base * (π^2/6)^d

open MvPolynomial
variable {ι : Type} [Fintype ι] {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

@[expose] public def multiplier (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) : ℝ :=
  ((x i:ℝ)+1) + (2*(evalZ p x:ℝ))^2 * volumeFactor x

public theorem multiplier_pos (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) :
    0 < multiplier p i x := by
  have := volumeFactor_pos x
  unfold multiplier
  positivity

@[expose] public def cell (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) (k : ℕ) : ℝ :=
  companion (evalZ p x) k / volumeFactor x +
    (ShiftZeta.kernel (evalZ p x) k).im / multiplier p i x

public theorem mass (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) :
    HasSum (cell p i x) (base / volumeFactor x + PositiveZeta.factor * PolynomialGrid.weight p i x) := by
  have a := ((companion_sum (evalZ p x)).div_const (volumeFactor x)).add
    ((ShiftZeta.sum (evalZ p x)).div_const (multiplier p i x))
  convert! a using 1
  simp only [PolynomialGrid.weight]
  split_ifs with e
  · simp [multiplier,e,div_eq_mul_inv]
  · simp

public theorem total (h : HasSum (PolynomialGrid.weight p i) S) :
    HasSum (fun x ↦ base / volumeFactor x + PositiveZeta.factor * PolynomialGrid.weight p i x)
      (correction (Fintype.card ι) + PositiveZeta.factor*S) := by
  simpa only [correction,mul_one_div] using
    ((volume_mass ι).mul_left base).add (h.mul_left PositiveZeta.factor)

end
end MandelbrotArea.HeightZeta
