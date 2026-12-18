module

public import MandelbrotArea.PositiveRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One positive rational summand with known correction
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.HeightZeta
noncomputable section

open PositiveZeta PolynomialGrid


open MvPolynomial

variable {ι : Type}

@[expose] public def term (q p : MvPolynomial ι ℤ) (u : ι → ℕ) : ℝ :=
  (evalZ q u:ℝ) / (evalZ p u:ℝ)

private lemma combine (y t b v : ℝ) (hb : 0 < b) (hv : 0 < v) :
    (b*(y^2+1+t^2) + v*(1+t^2)*(y^2-1+t^2)) /
      (v * (b + t^2*v) * (((y-t)^2+1)*((y+t)^2+1))) =
    ((y^2+1+t^2) / (((y-t)^2+1)*((y+t)^2+1))) / v +
      ((y^2-1-t^2) / (((y-t)^2+1)*((y+t)^2+1))) / (b+t^2*v) := by
  field_simp
  ring

variable [Fintype ι] (p : MvPolynomial ι ℤ) (i : ι)

public theorem row (x : ι → ℕ) (k : ℕ) :
    (term (Q p i) (P p i) ∘ sections.symm) (x,k) = cell p i x k := by
  have a (j : ι) : sections.symm (x,k) (some j) = x j := rfl
  have b : sections.symm (x,k) none = k := rfl
  rw [cell,ShiftZeta.kernel,ShiftZeta.readout,
    show 4*(evalZ p x:ℝ)^2=(2*(evalZ p x:ℝ))^2 by ring]
  have h := combine (point k) (2*(evalZ p x:ℝ)) ((x i:ℝ)+1) (volumeFactor x)
    (by positivity) (volumeFactor_pos x)
  simp only [comp_apply,term,P,Q,companion,evalZ,map_mul,map_ofNat,map_add,map_one,map_pow,
    eval_X,map_sub,eval_rename,eval_prod,a,b,comp_def,multiplier,volumeFactor,point] at h ⊢
  push_cast
  exact h

public theorem positive_term (u : Option ι → ℕ) : 0 < term (Q p i) (P p i) u := by
  obtain ⟨a,b⟩ := positive p i u
  exact div_pos (lt_of_lt_of_le (by norm_num) a)
    ((mul_pos (by norm_num) (volumeFactor_pos _)).trans_le b)

public theorem corrected {S : ℝ} (h : HasSum (PolynomialGrid.weight p i) S) :
    HasSum (term (Q p i) (P p i)) (correction (Fintype.card ι) + PositiveZeta.factor*S) := by
  rw [← sections.symm.hasSum_iff]
  refine nonneg_product (fun x ↦ (positive_term p i _).le) (fun x ↦ ?_) (total h)
  exact (mass p i x).congr_fun (row p i x)

end
end MandelbrotArea.HeightZeta
