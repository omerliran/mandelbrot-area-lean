module

public import MandelbrotArea.SurgeryPolynomial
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
# All earlier critical orbit values on a derivative tail disk are bounded
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Renorm.Visits

public lemma final_tail (n : ℕ) (x : ℂ) : tail (n+1) n x = 2*critical n x := by
  rw [Detector.tail_step (Nat.lt_succ_self _),tail,Nat.sub_self,product,mul_one]

public lemma final_bound (h : x ∈ tailRegion (n+1) B) :
    2*‖critical n x‖ ≤ B := by
  have u := h n (Nat.le_succ _)
  rwa [final_tail,norm_mul,Complex.norm_two] at u

public lemma grows (h : ‖x‖ ≤ ‖critical i x‖) (e : 2 ≤ ‖critical i x‖)
    (l : i ≤ j) : ‖critical i x‖ ≤ ‖critical j x‖ := by
  induction j, l using Nat.le_induction with
  | base => exact le_rfl
  | succ j l ih =>
    have q := norm_sub_norm_le ((critical j x)^2) (-x)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at q
    rw [critical]
    nlinarith only [q,ih,h,e]

public lemma all_phases (h : x ∈ tailRegion n B) (b : 1 ≤ B) (l : j < n) :
    ‖critical j x‖ ≤ B+2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt l).ne'
  have a := final_bound h
  have v : ‖x‖ ≤ B+2 := by
    by_contra! y
    have k := grows (x:=x) (i:=0) (by exact le_rfl) (by exact (show 2 ≤ ‖x‖ by linarith))
      (Nat.zero_le n)
    change ‖x‖ ≤ _ at k
    linarith only [b,k,a,y]
  by_contra! y
  have k := grows (v.trans y.le) (by linarith) (show j ≤ n by omega)
  linarith only [b,k,a,y]

public lemma diskAt.phases (t : diskAt f c n B) (b : 1 ≤ B) (l : j < n)
    (q : ‖z‖ < 1) : ‖critical j (f z)‖ ≤ B+2 :=
  all_phases (t.2.2.2 (mem_ball_zero_iff.mpr q)) b l

public lemma diskAt.tails (t : diskAt f c n B) (l : j ≤ n)
    (q : ‖z‖ < 1) : ‖tail n j (f z)‖ ≤ B :=
  t.2.2.2 (mem_ball_zero_iff.mpr q) j l

public lemma diskAt.analytic (t : diskAt f c n B) (z) (q : z ∈ ball (0:ℂ) 1) :
    AnalyticAt ℂ f z := t.1 z q

end
end MandelbrotArea.Periods.Surgery
