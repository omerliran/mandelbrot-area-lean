module

public import MandelbrotArea.QuarticOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Powers of a polynomial Euler operator
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

namespace Euler
variable {z : Point D} {i : Fin D} {b c : Indices D → ℂ}

public theorem mult {ι κ : Type} {f : ι → ℂ} {g : κ → ℂ} {a b : ℂ}
    (h : HasSum f a) (k : HasSum g b) :
    HasSum (fun u : ι × κ ↦ f u.1 * g u.2) (a*b) :=
  h.mul k (h.summable.norm.mul_norm k.summable.norm).of_norm

set_option maxHeartbeats 900000 in
public theorem independent (ι : Type) [Fintype ι] {κ : Type} {f : ι → κ → ℂ} {a : ι → ℂ}
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun k : ι → κ ↦ ∏ i, f i (k i)) (∏ i, a i) := by
  revert f a
  refine Fintype.induction_empty_option (P := fun α [Fintype α] ↦
    ∀ {f : α → κ → ℂ} {a : α → ℂ}, (∀ i, HasSum (f i) (a i)) →
      HasSum (fun k : α → κ ↦ ∏ i, f i (k i)) (∏ i, a i)) ?_ ?_ ?_ ι
  · intro α β _ e ih f a t
    let := Fintype.ofEquiv β e.symm
    rw [← (Equiv.arrowCongr e (Equiv.refl κ)).hasSum_iff,
      ← Fintype.prod_equiv e (fun i ↦ a (e i)) a (fun _ ↦ rfl)]
    refine (ih (f:=fun i ↦ f (e i)) (a:=fun i ↦ a (e i)) (fun i ↦ t (e i))).congr_fun fun x ↦ ?_
    rw [comp_apply]
    symm
    apply Fintype.prod_equiv e
    intro i
    simp
  · intro f a _
    simp
  · intro α _ ih f a t
    let b : (Option α → κ) ≃ κ × (α → κ) := Equiv.piOptionEquivProd
    rw [← b.symm.hasSum_iff,Fintype.prod_option]
    refine (mult (t none) (ih (f:=fun i ↦ f (some i)) (a:=fun i ↦ a (some i)) (fun i ↦ t (some i)))).congr_fun fun x ↦ ?_
    rw [comp_apply,Fintype.prod_option]
    rfl


public theorem geometric (g : openDisk z) :
    series (fun _ ↦ 1) z = ∏ j, (1-z j)⁻¹ := by
  have t := independent (Fin D) (κ:=ℕ) (f := fun i n ↦ z i ^ n)
    (a := fun i ↦ (1-z i)⁻¹) fun i ↦ hasSum_geometric_of_norm_lt_one (g i)
  simpa [series,mon] using t.tsum_eq

public theorem Op.iterate (p : Op D) (h : Good b) (k : ℕ) :
    Good (weighted (p.symbol^k) b) ∧
      ∀ z, openDisk z → p.act^[k] (series b) z = series (weighted (p.symbol^k) b) z := by
  induction k with
  | zero =>
    have y : weighted (1 : MvPolynomial (Fin D) ℤ) b = b := by
      ext x
      simp [weighted,evalZ]
    rw [pow_zero,y]
    exact ⟨h,fun _ _ ↦ rfl⟩
  | succ k ih =>
    have y : weighted (p.symbol^(k+1)) b = weighted p.symbol (weighted (p.symbol^k) b) := by
      ext x
      simp [pow_succ',weighted,evalZ,mul_assoc]
    rw [y]
    have a := p.apply ih.1
    refine ⟨a.1,fun z g ↦ ?_⟩
    rw [iterate_succ_apply',p.congr ih.2 _ g]
    exact a.2 _ g

end Euler

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
