module

public import MandelbrotArea.SurgeryCircuitGap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A nearest-center chart from a disk with few centers and bounded derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Cluster
open scoped Classical
variable {H : ↑components} {I W₀ : Finset (↑components)}

@[expose] public def scale (m n : ℕ) : ℝ :=
  4^(m+1) * Real.sqrt (n+1)

@[expose] public def cap (B C : ℝ) (m : ℕ) : ℝ :=
  2^m * C * Real.exp (170 + Real.log (2*B))

public lemma cap_pos (a : 1 ≤ C) (B : ℝ) (m : ℕ) :
    0 < cap B C m := by
  have z := one_pos.trans_le a
  unfold cap
  positivity

public lemma scale_one (m n : ℕ) : 1 ≤ scale m n := by
  have k := Real.sqrt_le_sqrt (show (1:ℝ) ≤ n+1 by simp)
  rw [Real.sqrt_one] at k
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) k

public lemma budget_le (b : 1 ≤ B) (n : ℕ) :
    budget n B ≤ (170 + Real.log (2*B)) * Real.sqrt (n+1) := by
  have k := Real.sqrt_le_sqrt (show (1:ℝ) ≤ n+1 by simp)
  rw [Real.sqrt_one] at k
  have t := Real.log_nonneg (show 1 ≤ 2*B by linarith only [b])
  unfold budget
  linarith only [le_mul_of_one_le_right t k]

public theorem disk_contact_budget (s : c ∉ attracting) (h : Nearest c n H)
    (a : 1 ≤ C) (l : Low c C n) (b : 1 ≤ B)
    (bk : 1 ≤ P) (e : budget n B ≤ (170 + Real.log (2*P)) * Real.sqrt (n+1))
    (d : ∀ x ∈ closedBall c (scale m n * dist c (central H).val), ‖dyn x n‖ ≤ B)
    (z : mass n (near c n (scale m n * dist c (central H).val)) ≤ m) :
    dist c (central H).val * jac H ≤ cap P C m := by
  let u := dist c (central H).val
  let t := Real.sqrt (n+1)
  let Q := 170 + Real.log (2*P)
  have p : 0 < u := center_dist_pos s H
  have q : 1 ≤ t := by simpa only [Real.sqrt_one,t] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n+1 by simp)
  have k : 0 ≤ Q := add_nonneg (by norm_num)
    (Real.log_nonneg (by linarith only [bk]))
  have v : 0 < t*u := mul_pos (one_pos.trans_le q) p
  rw [scale,mul_assoc] at d z
  obtain ⟨i,j,g⟩ := vacant v z
  have f : t*u ≤ 4^i * (t*u) :=
    le_mul_of_one_le_left v.le (one_le_pow₀ (by norm_num))
  have y : 1 ≤ n/period H := Nat.div_pos h.1 (period_pos H)
  refine g.nearest s h ((le_mul_of_one_le_left p.le q).trans f) b
    (fun _ w ↦ d _ (Gap.sphere_subset j v w)) a l k ?_ ?_
  · calc
      u * budget n B ≤ u * (Q*t) := mul_le_mul_of_nonneg_left e p.le
      _ = Q * (t*u) := by ring
      _ ≤ _ := mul_le_mul (le_mul_of_one_le_left k (by exact_mod_cast y))
        f v.le (by positivity)
  · have o : near c n (4^i * (t*u)) ⊆ near c n (4^(m+1) * (t*u)) := by
      intro V w
      have r := mem_near.mp w
      exact mem_near.mpr ⟨r.1,r.2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega : i ≤ m+1)) v.le)⟩
    exact (Finset.sum_le_sum_of_subset o).trans (z.trans (Nat.le_mul_of_pos_right m y))

public theorem disk_contact (s : c ∉ attracting) (h : Nearest c n H)
    (a : 1 ≤ C) (l : Low c C n) (b : 1 ≤ B)
    (d : ∀ x ∈ closedBall c (scale m n * dist c (central H).val), ‖dyn x n‖ ≤ B)
    (z : mass n (near c n (scale m n * dist c (central H).val)) ≤ m) :
    dist c (central H).val * jac H ≤ cap B C m :=
  disk_contact_budget s h a l b b (budget_le b n) d z

end Circuit

end
end MandelbrotArea.Periods.Surgery
