module

public import MandelbrotArea.IndependentSelector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Summable probability weights on the whole nonnegative lattice

Each coordinate contributes a telescoping series of total mass one.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section


open PolynomialGrid

@[expose] public def piece (k : ℕ) : ℝ := 1 / (((k:ℝ)+1)*(k+2))

public lemma piece_pos (k : ℕ) : 0 < piece k := by unfold piece; positivity

public lemma piece_eq (k : ℕ) : piece k = 1/((k:ℝ)+1) - 1/((k:ℝ)+1+1) := by
  unfold piece
  have e : (k:ℝ)+2 = k+1+1 := by ring
  rw [e]
  field_simp
  ring

public lemma tail_zero : Tendsto (fun n : ℕ ↦ 1/((n:ℝ)+1)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (f := fun n : ℕ ↦ (n:ℝ)) (fun _ ↦ le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop)

public lemma telescope (n : ℕ) : ∑ k ∈ Finset.range n, piece k = 1-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ,ih,piece_eq,Nat.cast_succ]; ring

public lemma piece_sum : HasSum piece 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ (piece_pos i).le)]
  simpa only [telescope,sub_zero] using tail_zero.const_sub 1

@[expose] public def quota {ι : Type} [Fintype ι] (x : ι → ℕ) : ℤ :=
  ∏ i, (((x i:ℤ)+1)*(x i+2))

public lemma quota_pos {ι : Type} [Fintype ι] (x : ι → ℕ) : 0 < quota x :=
  Finset.prod_pos fun _ _ ↦ by positivity

public theorem unit_mass (ι : Type) [Fintype ι] :
    HasSum (fun x : ι → ℕ ↦ 1/(quota x:ℝ)) 1 := by
  refine Fintype.induction_empty_option (P := fun α [Fintype α] ↦
    HasSum (fun x : α → ℕ ↦ 1/(quota x:ℝ)) 1) ?_ ?_ ?_ ι
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    rw [← (Equiv.arrowCongr e (Equiv.refl ℕ)).hasSum_iff]
    refine h.congr_fun ?_
    intro x
    simp only [comp_apply,quota]
    congr 2
    symm
    exact Fintype.prod_equiv e _ _ fun i ↦ by simp
  · simp [quota]
  · intro α _ a
    let e : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd
    rw [← e.symm.hasSum_iff]
    refine nonneg_product (fun x ↦ one_div_nonneg.mpr
      (Int.cast_pos.mpr (quota_pos _)).le) (fun k ↦ ?_) piece_sum
    rw [← mul_one (piece k)]
    refine (a.mul_left (piece k)).congr_fun fun x ↦ ?_
    rw [comp_apply,quota,quota,Fintype.prod_option,piece,one_div_mul_one_div]
    push_cast
    rfl

end
end MandelbrotArea.PureZeta
