module

public import MandelbrotArea.LogWeights
public import MandelbrotArea.SlotInjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transferring divergent mesh moments

Each successful site carries at least the stated mass even
though its individual heights might be much larger than 4^(n+1).
Grouping first by the sites and then by the mesh recovers the
moment of the original area increments.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open MvPolynomial PolynomialGrid ArithmeticTerm
open PositiveZeta (OnLattice Z)

open PositiveZeta (cost)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : MvPolynomial ι ℤ} {i : ι} {k : ℕ}

public lemma charge_lower {n : ℕ} {x : ι → ℕ} (a : evalZ p (square i x) = 0)
    (b : (x i+1)^2 = 4^(n+1))
    (s : Summable (fun q ↦ logWeight (poly p i) k (split.symm (x,q)))) :
    (n:ℝ)^k * (scale/4^(n+1)) ≤ ∑' q, logWeight (poly p i) k (split.symm (x,q)) := by
  have m : (square i x i:ℝ) + 1 = 4^(n+1) := by exact_mod_cast (sq_id i x).trans b
  have y : (body i x:ℝ) = 4^(n+1) := by unfold body; push_cast; exact_mod_cast b
  have t := row_sum p i x
  rw [PolynomialGrid.weight,a,ite_eq_left rfl,m] at t
  refine le_trans (b := (n:ℝ)^k * (scale * (1/volumeFactor x/3 + 1/4^(n+1)))) ?_
    (hasSum_le ?_ (t.mul_left _) s.hasSum)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_eq_mul_one_div scale]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (div_nonneg (one_div_nonneg.mpr (volumeFactor_pos _).le) (by norm_num))) scale_pos.le
  intro q
  have u : (4:ℝ)^(n+1) ≤ evalZ (poly p i) (split.symm (x,q)) := by
    rw [evaluate_point,← y]
    exact output_ge (body_pos _ _) (rest_pos _ _) _ _
  have l : (1:ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have r := Real.log_le_log (by positivity) u
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at r
  have e : (n:ℝ) ≤ Real.log (evalZ (poly p i) (split.symm (x,q)):ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e _)
    (one_div_nonneg.mpr (le_trans (by positivity) u))

variable {d : ℕ → ℕ} (D : Data d)

public theorem divergence (h : Summable (jump d)) (a : ¬Summable (momentCost d k)) :
    ¬Summable (cost (P D) k 1) := by
  intro s
  obtain ⟨X,j,t⟩ := sites D.spec
  let w : Site d × Ten → (Fin 3 ⊕ Fin D.m) ⊕ Fin 10 → ℕ :=
    fun u ↦ split.symm (X u.1,u.2)
  have g : Injective w := by
    rintro ⟨i,x⟩ ⟨m,y⟩ e
    have r : (X i,x) = (X m,y) := split.symm.injective e
    exact Prod.ext (j (Prod.mk.inj r).1) (Prod.mk.inj r).2
  have v := (log_sum (convergent D h) s).comp_injective g
  have b : Summable (fun i : Site d ↦ (i.1:ℝ)^k * (scale/4^(i.1+1))) :=
    v.prod.of_nonneg_of_le (fun _ ↦ by have := scale_pos; positivity)
      (fun i ↦ charge_lower (t i).1 (t i).2 (v.prod_factor i))
  apply a
  refine (b.sigma.div_const scale).congr fun n ↦ ?_
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    momentCost,jump]
  have := scale_pos
  field_simp

end
end MandelbrotArea.OrdinaryZeta
