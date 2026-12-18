module

public import MandelbrotArea.DoubleGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An explicit error bound for the quadratic growth law

The estimates below use natural logarithms. Passing to the canonical
height leaves a one-sided error of at most log 2.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

open CurveHeight (canonicalHeight canonicalHeight_nsmul canonicalHeight_limit)

public lemma log_growth (Q : E.Point) :
    4 * Real.log (W 2 Q) ≤ Real.log (W 2 ((2:ℕ) • Q)) ∧
      Real.log (W 2 ((2:ℕ) • Q)) ≤ 4 * Real.log (W 2 Q) + 2 * Real.log 2 := by
  have v : (0:ℝ) < W 2 Q := by exact_mod_cast W_pos 2 Q
  have u : (0:ℝ) < W 2 ((2:ℕ) • Q) := by exact_mod_cast W_pos 2 _
  have d := Real.log_le_log (pow_pos v 4) (show (W 2 Q : ℝ)^4 ≤ W 2 ((2:ℕ) • Q)
    by exact_mod_cast (growth Q).1)
  have k := Real.log_le_log u (show (W 2 ((2:ℕ) • Q):ℝ) ≤ 4*(W 2 Q:ℝ)^4
    by exact_mod_cast (growth Q).2)
  rw [Real.log_mul (by norm_num) (by positivity),show (4:ℝ)=2^2 by norm_num,
    Real.log_pow,Real.log_pow] at k
  rw [Real.log_pow] at d
  norm_num at d k
  exact ⟨d,by linarith⟩

private def app (Q : E.Point) (n : ℕ) : ℝ :=
  (1/4:ℝ)^n * Real.log (W 2 ((2^n:ℕ) • Q))

private lemma between (Q : E.Point) (n : ℕ) :
    Real.log (W 2 Q) ≤ app Q n ∧
      app Q n ≤ Real.log (W 2 Q) + (1-(1/4:ℝ)^n)*Real.log 2 := by
  induction n with
  | zero => simp [app]
  | succ n ih =>
    have d := log_growth ((2^n:ℕ) • Q)
    have p : 0 ≤ (1/4:ℝ)^n := by positivity
    unfold app at *
    rw [pow_succ,pow_succ',mul_smul]
    constructor
    · linarith only [ih.1,mul_le_mul_of_nonneg_left d.1 p]
    · linarith only [ih.2,mul_le_mul_of_nonneg_left d.2 p,
        mul_nonneg p (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

public theorem error (Q : E.Point) :
    Real.log (W 2 Q) ≤ 8*canonicalHeight Q ∧
      8*canonicalHeight Q ≤ Real.log (W 2 Q) + Real.log 2 := by
  have t : Tendsto (app Q) atTop (𝓝 (8*canonicalHeight Q)) := by
    have h := (canonicalHeight_limit ((2:ℕ) • Q)).const_mul 2
    rw [canonicalHeight_nsmul] at h
    convert h using 1
    · funext n
      rw [app,W,log_Hx,← mul_smul,← mul_smul,mul_comm (2:ℕ)]
      ring
    · push_cast
      ring
  refine ⟨ge_of_tendsto t (Eventually.of_forall fun n ↦ (between Q n).1),le_of_tendsto t
    (Eventually.of_forall fun n ↦ (between Q n).2.trans (add_le_add_right ?_ _))⟩
  exact mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) (sub_le_self _ (by positivity))

end
end MandelbrotArea.Explicit
