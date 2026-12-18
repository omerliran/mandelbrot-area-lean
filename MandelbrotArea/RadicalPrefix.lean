module

public import MandelbrotArea.RadicalNewton
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An unconditional range of increasing coefficient ratios
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

public lemma predecessor {v : ℕ → ℝ} (p : v 0 = 1) (h : ∀ i < n, 40*v i ≤ v (i+1)) (l : j ≤ n) :
    0 < v (n-j) ∧ v (n-j) ≤ ((1:ℝ)/40)^j * v n := by
  have a (i : ℕ) (e : i ≤ n) : 0 < v i := by
    induction i with
    | zero => rw [p]; norm_num
    | succ i ih => exact (mul_pos (by norm_num) (ih (by omega))).trans_le (h i e)
  refine ⟨a _ (Nat.sub_le _ _),?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have m := h (n-(j+1)) (by omega)
    rw [show n-(j+1)+1=n-j by omega] at m
    rw [pow_succ]
    linarith only [m,ih (by omega)]

public lemma forward_step (p : Signs σ)
    (h : ∀ i < n, 40*jet (invProd σ q) i ≤ jet (invProd σ q) (i+1)) :
    2*count σ q * jet (invProd σ q) n ≤ (n+1:ℝ)*jet (invProd σ q) (n+1) := by
  let v := jet (invProd σ q)
  have y : v 0 = 1 := by simp [v,jet_zero,invProd,product_zero]
  have w : 0 < v n := by simpa using (predecessor y h (Nat.zero_le n)).1
  have z : (∑ i ∈ Finset.range n, -(jet (total σ q) (i+1)*v (n-(i+1)))) ≤
      count σ q / 2 * v n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_tail p q n) w.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i e ↦ ?_
    have g := predecessor y h (show i+1 ≤ n from Finset.mem_range.mp e)
    rw [← neg_mul,mul_assoc]
    exact mul_le_mul (neg_le_abs _) g.2 g.1.le (abs_nonneg _)
  rw [Finset.sum_neg_distrib] at z
  rw [newton]
  unfold v at z
  linarith only [z]

public theorem initial (p : Signs σ) (e : 20*(n+1:ℝ) ≤ count σ q) :
    0 < jet (invProd σ q) n ∧ 40*jet (invProd σ q) n ≤ jet (invProd σ q) (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h (i : ℕ) (l : i < n) : 40*jet (invProd σ q) i ≤ jet (invProd σ q) (i+1) := by
      have k : (i:ℝ) < n := by exact_mod_cast l
      exact (ih i l (by linarith only [k,e])).2
    have y : jet (invProd σ q) 0 = 1 := by simp [jet_zero,invProd,product_zero]
    have w : 0 < jet (invProd σ q) n := by
      simpa using (predecessor y h (Nat.zero_le n)).1
    refine ⟨w,le_of_mul_le_mul_left ?_ (show 0 < (n+1:ℝ) by positivity)⟩
    refine le_trans ?_ (forward_step p h)
    linarith only [mul_le_mul_of_nonneg_right e w.le]

public theorem initial_entries (a : ℝ) (e : 20*(n+1:ℝ) ≤ count (word a q) q) :
    0 < entries (letters a q) q n ∧
      40*entries (letters a q) q n ≤ entries (letters a q) q (n+1) := by
  have y := initial (word_signs _ _) e
  rw [← orbit_jet,← orbit_jet] at y
  exact_mod_cast y

end Radical

end
end MandelbrotArea.Rigidity.Segment
