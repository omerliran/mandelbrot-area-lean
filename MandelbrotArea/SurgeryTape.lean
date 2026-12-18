module

public import MandelbrotArea.SurgeryResidual
import Mathlib.Analysis.Calculus.Deriv.Polynomial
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
# Verification of forward and backward polynomial residuals
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Detector.Tape

open Polynomial

variable {T : Tape} {P : ℂ[X]} {b : ℕ}

public lemma Correct.phase (u : T.Correct P n b) (v : ‖z‖ ≤ 1) (l : j ≤ n) :
    ‖critical j (P.eval z) - (T.orbit j).eval z‖ ≤ T.phaseError j := by
  induction j with
  | zero =>
    simpa only [eval_sub,critical,id_eq] using (eval_le (P-T.orbit 0) v).trans u.start
  | succ j ih =>
    let Q := (T.orbit j)^2+P-T.orbit (j+1)
    have w : critical (j+1) (P.eval z) - (T.orbit (j+1)).eval z =
        Q.eval z + ((critical j (P.eval z))^2 - (T.orbit j).eval z ^ 2) := by
      rw [critical]
      unfold Q
      rw [eval_sub,eval_add,eval_pow]
      ring
    rw [w]
    exact (norm_add_le _ _).trans ((add_le_add (eval_le Q v)
      (square_error (eval_le _ v) (ih (by omega)))).trans (u.step _ l))

public lemma Correct.tails (u : T.Correct P n b) (v : ‖z‖ ≤ 1) (l : j ≤ n) :
    ‖tail n j (P.eval z) - (T.tails j).eval z‖ ≤ T.tailError j := by
  induction l using Nat.decreasingInduction with
  | self =>
    simpa only [tail,Nat.sub_self,product,eval_sub,eval_one] using
      (eval_le (1-T.tails n) v).trans u.last
  | of_succ j m ih =>
    let Q := 2*T.orbit j*T.tails (j+1)-T.tails j
    have w : tail n j (P.eval z) - (T.tails j).eval z =
        Q.eval z + 2*(critical j (P.eval z)*tail n (j+1) (P.eval z) -
          (T.orbit j).eval z * (T.tails (j+1)).eval z) := by
      rw [tail_step m]
      unfold Q
      simp only [eval_sub,eval_mul,eval_ofNat]
      ring
    rw [w]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_two]
    exact (add_le_add (eval_le Q v) (mul_le_mul_of_nonneg_left
      (prod_error (eval_le _ v) (eval_le _ v) (u.phase v (by omega)) ih)
      (by norm_num))).trans (u.back j m)

public theorem Correct.region (u : T.Correct P n b) (v : ‖z‖ ≤ 1) :
    P.eval z ∈ tailRegion n ((2:ℝ)^b) := by
  intro j m
  have h := norm_le_norm_sub_add (tail n j (P.eval z)) ((T.tails j).eval z)
  rw [add_comm] at h
  exact h.trans ((add_le_add (eval_le _ v) (u.tails v m)).trans (u.bound j m))

public lemma Correct.diskAt (u : T.Correct P n b) (v : P.eval 0 = c)
    (i : InjOn (fun z ↦ P.eval z) (ball 0 1)) :
    Surgery.diskAt (fun z ↦ P.eval z) c n ((2:ℝ)^b) :=
  ⟨fun _ _ ↦ P.differentiable.analyticAt _,i,v,
    fun _ m ↦ u.region (mem_ball_zero_iff.mp m).le⟩

end Detector.Tape

end
end MandelbrotArea.Periods.Surgery
