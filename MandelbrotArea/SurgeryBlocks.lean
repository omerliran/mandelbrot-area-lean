module

public import MandelbrotArea.SurgeryTower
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
# Rounding the length down to a whole number of returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

@[expose] public def blocks (q n : ℕ) := (n/q)*q

public lemma blocks_le (q n : ℕ) : blocks q n ≤ n := Nat.div_mul_le_self _ _

public lemma short (l : 0 < q) : n-blocks q n ≤ q := by
  unfold blocks
  have e := Nat.mod_add_div n q
  rw [mul_comm q] at e
  have h := Nat.mod_lt n l
  omega

public lemma no_multiple (l : 0 < q) (m : blocks q n ≤ i) (h : i < n) : ¬ q ∣ i+1 := by
  rintro ⟨k,t⟩
  rw [mul_comm] at t
  have p : k ≤ n/q := (Nat.le_div_iff_mul_le l).mpr (by omega)
  have w : i+1 ≤ blocks q n := by rw [t]; exact Nat.mul_le_mul_right _ p
  omega

public lemma cut_product (x : ℂ) (l : j ≤ n) (k : ℕ) :
    tail (n+k) j x = tail n j x * product x n k := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    have v : tail (n+(k+1)) j x =
        2 * critical (n+k) x * tail (n+k) j x := by
      rw [tail,tail,show n+(k+1)-j=n+k-j+1 by omega,product,Nat.add_sub_of_le (by omega)]
    rw [v,ih,product]
    ring

public lemma Buffer.lower (buf : Buffer c q U δ) (t : tracks c x n δ)
    (l : blocks q n + k ≤ n) : δ^k ≤ ‖product x (blocks q n) k‖ := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    have j : blocks q n + k < n := by omega
    have m := buf.protects t j.le (no_multiple buf.period_pos' (Nat.le_add_right _ _) j)
    rw [product,norm_mul,norm_mul,Complex.norm_two,pow_succ']
    exact mul_le_mul (by linarith [buf.pos]) (ih (by omega))
      (pow_nonneg buf.pos.le _) (by positivity)

public lemma Buffer.round (buf : Buffer c q U δ) (t : tracks c x n δ)
    (h : x ∈ tailRegion n B) : x ∈ tailRegion (blocks q n) (B/δ^q) := by
  have l := blocks_le q n
  have k := Nat.add_sub_of_le l
  have d := buf.lower t k.le
  have y := (pow_le_pow_of_le_one buf.pos.le buf.small (short (n:=n) buf.period_pos')).trans d
  intro j v
  rw [le_div_iff₀ (pow_pos buf.pos _)]
  apply (mul_le_mul_of_nonneg_left y (norm_nonneg _)).trans
  rw [← norm_mul,← cut_product x v,k]
  exact h j (v.trans l)

end Tower

end
end MandelbrotArea.Periods.Surgery
