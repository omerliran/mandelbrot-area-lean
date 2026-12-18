module

public import MandelbrotArea.LocalCubicRatePhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A short cycle with enough contraction forces an early comparable return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

open Surgery Surgery.Capture
variable {p : ℂ} {U : Set ℂ} {f : ℂ → ℂ}

/-- No visit in the initial 1/q fraction at the terminal scale. -/
@[expose] public def Delayed (c : ℂ) (n q : ℕ) : Prop :=
  ∀ i : ℕ, q*(i+1) < n+1 → 16*‖critical n c‖ ≤ ‖critical i c‖

public lemma laps (s : 0 < m) (u : 0 < q) (v : 8*q*m ≤ N) :
    ∃ k, N ≤ 8*q*(m*k) ∧ k+1 ≤ N/m ∧ q*(m*(k+1)+N%m) < N := by
  let k := N/(2*q*m)
  have t := Nat.mul_div_le N (2*q*m)
  have b := Nat.lt_mul_div_succ N (show 0 < 2*q*m by positivity)
  change 2*q*m*k ≤ N at t
  change N < 2*q*m*(k+1) at b
  have a : 0 < q*m := Nat.mul_pos u s
  have h : q*(N%m) < q*m := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt N s) u
  have y : q*(m*(k+1)+N%m) < N := by linarith only [t,v,h,a]
  refine ⟨k,by linarith only [b,v],?_,y⟩
  apply (Nat.le_div_iff_mul_le s).mpr
  have w := Nat.le_mul_of_pos_left (m*(k+1)+N%m) u
  rw [Nat.mul_comm]
  omega

public lemma revisit (a : Large c p n g U) (v : 0 < ‖mulAt c p (n+1)‖)
    (u : 0 < q) (h : 8*q*(n+1) ≤ N+1)
    (w : 512^(8*q)*‖mulAt c p (n+1)‖^((N+1)/(n+1)) < 1) :
    ¬ Delayed c N q := by
  obtain ⟨k,t,d,l⟩ := laps (Nat.succ_pos _) u h
  have r := Nat.mod_lt (N+1) (Nat.succ_pos n)
  have G : (N+1)/(n+1) ≤ 8*q*k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    exact (Nat.mul_div_le (N+1) (n+1)).trans (t.trans_eq (by ring))
  have f : 512*‖mulAt c p (n+1)‖^k < 1 := by
    by_contra! b
    have e := one_le_pow₀ b (n:=8*q)
    rw [mul_pow,← pow_mul,Nat.mul_comm k] at e
    exact w.not_ge (e.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one v.le a.phase.multiplier_lt.le G) (by positivity)))
  have e := repeat_phase a v (Nat.le_of_lt_succ r) d (by
    rw [pow_succ,← mul_assoc]; exact mul_lt_of_lt_one_left v f)
  rw [Nat.div_add_mod] at e
  let i := (n+1)*(k+1)+(N+1)%(n+1)
  have p₀ : 0 < i := by unfold i; positivity
  obtain ⟨j,y⟩ := Nat.exists_eq_succ_of_ne_zero p₀.ne'
  change ‖(quad c)^[i] 0‖ ≤ _ at e
  change q*i < N+1 at l
  rw [y,zero_start,zero_start] at e
  rw [y] at l
  intro z
  have g₀ := z j l
  have H : (quad c)^[N+1] 0 ≠ 0 := by
    intro E
    have x := a.phase.multiplier_lt
    have F := phase a v (Nat.le_of_lt_succ r)
      (k:=(N+1)/(n+1)) (by
        have B := pow_le_pow_of_le_one v.le x.le d
        linarith only [B,mul_lt_of_lt_one_left v f,show ‖mulAt c p (n+1)‖^(k+1) =
          ‖mulAt c p (n+1)‖^k * ‖mulAt c p (n+1)‖ from pow_succ _ _])
    rw [Nat.div_add_mod,E,dist_zero_left] at F
    have W := norm_pos_iff.mpr (point_nonzero (norm_pos_iff.mp v) _ r)
    unfold point at W
    linarith only [F,W]
  rw [zero_start] at H
  linarith only [e,g₀,norm_pos_iff.mpr H]

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
