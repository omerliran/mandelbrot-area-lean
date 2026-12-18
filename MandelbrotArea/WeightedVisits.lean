module

public import MandelbrotArea.VisitBlocks
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Recurrence forces derivative growth at strict record times

Compare the two quantities against the same positive increasing
weight. The comparison is uniform if multiplying a time by k
increases its weight by at least a factor of ten.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

public structure Weight (w : ℕ → ℝ) (k : ℕ) : Prop where
  pos : ∀ i, 0 < w i
  mono : Monotone w
  step : 0 < k
  grow : ∀ i j, (i+1)*k ≤ j+1 → 10*w i ≤ w j

variable {w : ℕ → ℝ}

public lemma first_block (h : InfiniteReturns c) (p : 0 < k)
    (a : ∀ i, (i+1)*k ≤ n → 10*‖critical n c‖ ≤ ‖critical i c‖) :
    ∃ j ≤ n, selected c (2*‖critical n c‖) j ∧
      1 ≤ 32*k*‖critical n c‖*‖dyn c j‖ := by
  have d := norm_pos_iff.mpr (h.no_center n)
  have l : n+1 ≤ (n/k+1)*k := by
    rw [Nat.succ_mul]
    have v := Nat.mod_lt n p
    have b := Nat.div_add_mod n k
    rw [mul_comm k] at b
    omega
  have m : clearance c (n/k+1-1) (5*(2*‖critical n c‖)) := by
    rw [Nat.add_sub_cancel]
    intro i y
    have v := (Nat.le_div_iff_mul_le p).mp (Nat.succ_le_of_lt y)
    linarith [a i v]
  obtain ⟨j,g,u,b⟩ := big_record h (by positivity : 0 < 2*‖critical n c‖)
    m l n.lt_succ_self (by linarith)
  exact ⟨j,Nat.le_of_lt_succ g,u,by linarith⟩

public theorem weighted (h : InfiniteReturns c) (u : Weight w k) (n : ℕ) :
    ∃ j ≤ n, (∀ i < j, ‖critical j c‖ < ‖critical i c‖) ∧
      w j * ‖critical j c‖ < 2*(w n * ‖critical n c‖) ∧
      w j ≤ 32*k*(w n * ‖critical n c‖)*‖dyn c j‖ ∧
      1 ≤ 16*k*‖dyn c (j+1)‖ := by
  obtain ⟨i,p,v⟩ := (Finset.range (n+1)).exists_min_image (fun j ↦ w j * ‖critical j c‖)
    ⟨n,Finset.mem_range.mpr n.lt_succ_self⟩
  have l := Nat.le_of_lt_succ (Finset.mem_range.mp p)
  have m (t) (b : t ≤ n) := v t (Finset.mem_range.mpr (Nat.lt_succ_of_le b))
  have a (t) (b : (t+1)*k ≤ i) : 10*‖critical i c‖ ≤ ‖critical t c‖ := by
    have f := Nat.le_mul_of_pos_right (t+1) u.step
    apply le_of_mul_le_mul_left _ (u.pos t)
    linarith [mul_le_mul_of_nonneg_right (u.grow t i (by omega)) (norm_nonneg (critical i c)),
      m t (by omega)]
  obtain ⟨j,d,g,q⟩ := first_block h u.step a
  have C : ‖critical i c‖ ≤ ‖critical j c‖ :=
    le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (u.mono d) (norm_nonneg _)).trans
      (m j (d.trans l))) (u.pos j)
  refine ⟨j,d.trans l,g.2,?_,?_,?_⟩
  · have t := mul_lt_mul_of_pos_left g.1 (u.pos j)
    linarith [mul_le_mul_of_nonneg_right (u.mono d) (norm_nonneg (critical i c)),m n le_rfl]
  · refine (u.mono d).trans ?_
    have b := mul_le_mul_of_nonneg_right (m n le_rfl)
      (show 0 ≤ 32*(k:ℝ)*‖dyn c j‖ by positivity)
    linarith only [b,mul_le_mul_of_nonneg_left q (u.pos i).le]
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith [mul_le_mul_of_nonneg_right C (show 0 ≤ (k:ℝ)*‖dyn c j‖ by positivity)]

end
end MandelbrotArea.Periods.Renorm.Visits
