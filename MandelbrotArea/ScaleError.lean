module

public import MandelbrotArea.ExpansionBlock
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Taylor control at the renormalized scale

Applying Schwarz twice on a complex line suffices. No asymptotic
notation or implicit constants are used. The cutoff of 64 is chosen
for convenience and is not claimed optimal.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

public theorem twice_schwarz {f : ℂ → ℂ} {R B : ℝ} (p : 1 < R)
    (a : ∀ z : ℂ, AnalyticAt ℂ f z) (e : f 0 = 0)
    (small : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ B) :
    ‖f 1 - deriv f 0‖ ≤ 2*B/R^2 := by
  have p' : 0 < R := zero_lt_one.trans p
  have m : MapsTo f (ball 0 R) (closedBall (f 0) B) := by
    rw [e]
    exact fun z hz ↦ mem_closedBall_zero_iff.mpr (small z (mem_ball_zero_iff.mp hz))
  have d (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : ‖dslope f 0 z‖ ≤ B/R :=
    Complex.norm_dslope_le_div_of_mapsTo_ball
      (fun x _ ↦ (a x).differentiableAt.differentiableWithinAt) m hz
  have n : MapsTo (dslope f 0) (ball 0 R) (closedBall (dslope f 0 0) (2*B/R)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (d z hz) (d 0 (mem_ball_self p'))).trans_eq
      (by ring))
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun x _ ↦ (a x).dslope.differentiableAt.differentiableWithinAt) n
    (show (1:ℂ) ∈ ball 0 R from mem_ball_zero_iff.mpr (by simpa))
  have u := sub_smul_dslope f 0 1
  rw [sub_zero,one_smul,e,sub_zero] at u
  rw [dist_eq_norm,u,dslope_same,dist_zero_right,norm_one,mul_one,div_div,← sq] at h
  exact h

public lemma zoom_small {m : ℕ} (l : 64 ≤ m) :
    (3/10:ℝ)^m ≤ 1/100 := by
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num) l).trans (by norm_num)

public lemma zoom_room {m : ℕ} (l : 64 ≤ m) {x : ℝ} (p : 0 < x)
    (u : x ≤ (3/10:ℝ)^m) : 20*x^2 < radius m := by
  have v := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9/20) (by norm_num) l
  have d : 2000*(9/20:ℝ)^m < 1 := by
    exact (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2000)).trans_lt (by norm_num)
  rw [show (9:ℝ)/20=(3/10)^2*5 by norm_num,mul_pow,← pow_mul,Nat.mul_comm 2 m,pow_mul] at d
  rw [radius,lt_div_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le u 2) (show 0 ≤ (5:ℝ)^m by positivity)
  linarith

public lemma zoom_error {m : ℕ} (l : 64 ≤ m) {x : ℝ} (p : 0 < x)
    (u : x ≤ (3/10:ℝ)^m) : 2*1/(radius m/(20*x^2))^2/x ≤ 1/1000 := by
  have v := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 27/40) (by norm_num) l
  have d : 8000000*(27/40:ℝ)^m ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 8000000)).trans (by norm_num)
  rw [show (27:ℝ)/40=(3/10)^3*5^2 by norm_num,mul_pow,← pow_mul,Nat.mul_comm 3 m,pow_mul,
    ← pow_mul (5:ℝ) 2 m,Nat.mul_comm 2 m,pow_mul] at d
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le u 3)
    (show 0 ≤ ((5:ℝ)^m)^2 by positivity)
  have e : 2*1/(radius m/(20*x^2))^2/x = 8000000*x^3*(5^m)^2 := by
    unfold radius
    field_simp
    norm_num
  rw [e]
  linarith

end
end MandelbrotArea.Periods.Renorm
