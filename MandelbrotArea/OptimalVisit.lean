module

public import MandelbrotArea.OptimalEnvelope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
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
# The two complementary visit costs
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Optimal

open Real
variable {x y t b u v s r R : ℝ} {c : ℂ} {n i j m : ℕ}

public lemma balance_cont (p : 0 ≤ x) (l : x < 1) : ContinuousAt balance x := by
  rcases p.eq_or_lt with rfl|q
  · have t : ContinuousAt ratio 0 := by unfold ratio;fun_prop (disch:=norm_num)
    have u : ContinuousAt (fun x ↦ ratio x ^ share) 0 :=
      (Real.continuousAt_rpow_const (ratio 0) share (Or.inr share_pos.le)).comp t
    have v : ContinuousAt (fun x ↦ log (1+ratio x^share)) 0 :=
      (continuousAt_const.add u).log (by simp [ratio,Real.zero_rpow share_pos.ne'])
    unfold balance
    exact ((continuousAt_const.mul v).add
      ((continuousAt_const.sub continuousAt_id).log (by simp))).sub
        (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log (by simp)))
  exact (slope q l).continuousAt

public lemma chord (p : 0 ≤ x) (l : y < 1) (d : x < y) :
    ∃ z ∈ Ioo x y, deriv balance z = (balance y-balance x)/(y-x) :=
  exists_deriv_eq_slope _ d (fun _ h ↦
    (balance_cont (p.trans h.1) (h.2.trans_lt l)).continuousWithinAt) fun _ h ↦
      (slope (p.trans_lt h.1) (h.2.trans l)).differentiableAt.differentiableWithinAt

public lemma lower (p : 0 < b) (l : b < 1) : 0 ≤ balance b := by
  by_contra! t
  rcases lt_trichotomy b (1/2) with e|rfl|e
  · obtain ⟨x,⟨u,v⟩,k⟩ := chord le_rfl l p
    obtain ⟨y,⟨m,j⟩,w⟩ := chord p.le (by norm_num) e
    rw [balance_zero,sub_zero,sub_zero] at k
    rw [balance_half,zero_sub] at w
    have a := (sign u (v.trans l)).2.mp
      (k.trans_le (div_nonpos_of_nonpos_of_nonneg t.le p.le))
    have d := (no_peak u (v.trans m).le j.le).trans (max_le a le_rfl)
    have z := (sign (p.trans m) (j.trans (by norm_num))).2.mpr d
    exact (div_pos (neg_pos.mpr t) (sub_pos.mpr e)).not_ge (w.symm.trans_le z)
  · exact t.ne balance_half
  obtain ⟨x,⟨u,v⟩,k⟩ := chord (by norm_num) l e
  have y := (sign (by linarith) (v.trans l)).1.mpr (right_sign u.le (v.trans l))
  rw [balance_half,sub_zero] at k
  exact (div_neg_of_neg_of_pos t (sub_pos.mpr e)).not_ge (k ▸ y)

/-- The choice of the test radius is unique, but existence suffices. -/
public theorem choose (p : 0 < u) : ∃ b, 0 < b ∧ b < 1 ∧ ratio b = u := by
  let F (x : ℝ) := 2*x^2-u*(1-x)
  obtain ⟨b,l,k⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn F (Icc 0 1) by unfold F;fun_prop)
    (show 0 ∈ Icc (F 0) (F 1) by constructor <;> unfold F <;> linarith)
  change 2*b^2-u*(1-b) = 0 at k
  have a : 0 < b := l.1.lt_of_ne (by intro e;rw [← e] at k;linarith)
  have d : b < 1 := l.2.lt_of_ne (by intro e;rw [e] at k;norm_num at k)
  exact ⟨b,a,d,(div_eq_iff (sub_pos.mpr d).ne').mpr (sub_eq_zero.mp k)⟩

public theorem envelope (p : 0 < b) (l : b < 1) :
    (1+b)^2*(ratio b+b) ≤ b*(1+(ratio b)^share)^exponent := by
  have y := ratio_pos p l
  have d := sub_pos.mpr l
  have t : (1+b)^3 ≤ (1+(ratio b)^share)^exponent*(1-b) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
      log_mul (by positivity) d.ne',log_rpow (by positivity)]
    norm_num
    exact sub_nonneg.mp (lower p l)
  have g : ratio b+b = b*(1+b)/(1-b) := by rw [ratio];field_simp;ring
  rw [g,← mul_div_assoc,div_le_iff₀ d]
  linarith only [mul_le_mul_of_nonneg_left t p.le]

end Optimal

end
end MandelbrotArea.Periods.Renorm.Visits
