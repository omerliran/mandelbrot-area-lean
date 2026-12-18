module

public import MandelbrotArea.TransportLocation
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A smaller cost for the depth criterion
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

namespace Translation

variable {T S : ℝ}

/-- A signed test in terms of the terminal conformal radius R. -/
@[expose] public def PrefixTest (a : ℂ) (n : ℕ) (R : ℝ) :=
  signedSum a n ≠ 0 ∧
  640*‖critical n a‖*cost a ‖signedSum a n‖ (n+1) ≤ R*‖signedSum a n‖^2

public lemma of_deep (h : Deep a n R) (d : dyn a n ≠ 0) : PrefixTest a n R := by
  have k := (deep_iff d).mp h
  have p : signedSum a n ≠ 0 := by
    apply norm_pos_iff.mp
    rw [signedSum_norm d]
    exact div_pos h.regular (norm_pos_iff.mpr d)
  have q : ‖signedSum a n‖ ≤ weights a n := partialSum_le le_rfl
  refine ⟨p,le_trans ?_ k.le⟩
  linarith only [mul_le_mul_of_nonneg_left (upper_cost q) (norm_nonneg (critical n a)),
    mul_nonneg (norm_nonneg (critical n a)) (sq_nonneg (weights a n))]

namespace PrefixTest
variable (h : PrefixTest a n R) (e : critical n a ≠ 0) (hg : Chain a n f)
    (rad : ‖dyn a n‖*‖deriv f 0‖ = R)
include h e hg rad

public lemma light :
    ∃ T, Light a n T ‖signedSum a n‖ ∧
      2*Return.radius a n = T*‖deriv f 0‖ ∧
      ‖dyn a n‖*‖deriv f 0‖*T*‖signedSum a n‖ = 4*‖critical n a‖ := by
  have u := norm_pos_iff.mpr e
  have v := norm_pos_iff.mpr h.1
  have d := chain_regular hg le_rfl
  have m := norm_pos_iff.mpr d
  have b := norm_pos_iff.mpr hg.initial.regular
  have k : 0 < R := rad ▸ mul_pos m b
  let T := 4*‖critical n a‖/(R*‖signedSum a n‖)
  have y : 160*T*cost a ‖signedSum a n‖ (n+1) ≤ ‖signedSum a n‖ := by
    unfold T
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h.2]
  refine ⟨T,⟨by unfold T;positivity,v,partialSum_le le_rfl,y⟩,?_,?_⟩
  · rw [Return.radius]
    unfold T
    rw [signedSum_norm d,← rad]
    have z := signedSum_regular d h.1
    field_simp
    ring
  rw [rad]
  unfold T
  field_simp

public theorem comparison : Comparison a n (Return.radius a n) 8 := by
  obtain ⟨T,P,b,y⟩ := h.light e hg rad
  have u := norm_pos_iff.mpr e
  have w := signedSum_regular (chain_regular hg le_rfl) h.1
  refine ⟨by unfold Return.radius;positivity,?_,?_,?_,?_⟩
  · rw [Return.radius,mul_div_cancel₀ _ w.ne']
  · intro c l
    rw [dist_eq_norm,b] at l
    exact (P.taylor hg l rfl).trans_lt (by linarith only [y,u])
  · intro c l i k
    rw [dist_eq_norm,b] at l
    exact P.nonzero hg l k
  · intro c l
    rw [dist_eq_norm,b] at l
    exact ChainControl.derivative hg P.delta P.total l

public theorem center :
    ∃ C : ↑components, period C = n+1 ∧ dist a (central C).val ≤ Return.radius a n ∧
      Periods.score a C ≤ (48*‖dyn a (n+1)‖)^2 := by
  simpa only [show (6:ℝ)*8 = 48 by norm_num] using (h.comparison e hg rad).center

end PrefixTest

end Translation

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
