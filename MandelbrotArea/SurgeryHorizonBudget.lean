module

public import MandelbrotArea.SurgeryHorizonDecay
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A bound on the multiplier depth visible from a nearby nonattracting parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

public lemma depth (d : m = k*period G) (w : ‖z‖ < 1) (l : 1/32 ≤ ‖z‖)
    (p : 0 < R) (s : Schottky.clear (Dirichlet.g G z) R (m+period G))
    (u : c ∉ attracting) (q : dist c (Dirichlet.g G z) ≤ R/200000000) :
    k*(1-‖z‖) ≤ 6000*(1+Real.log (m+1)) := by
  have j := Real.log_nonneg (show (1:ℝ) ≤ m+1 by simp)
  have v := period_pos G
  have y : k ≤ m := by rw [d]; exact Nat.le_mul_of_pos_right _ v
  rcases Nat.eq_zero_or_pos m with h|h
  · rw [show k = 0 by omega,Nat.cast_zero,zero_mul]
    positivity
  rcases le_total ‖z‖ (Circuit.testRadius m) with b|b
  · have n : dyn (Dirichlet.g G z) m ≠ 0 := dyn_before_return (fun i hi ↦
      s _ (mem_ball_self p) i (by omega))
    obtain ⟨y,a⟩ := anchor G w l k
    rw [← d] at a
    have t : 1 ≤ (32/(1-‖z‖))^7 :=
      one_le_pow₀ ((one_le_div (sub_pos.mpr w)).mpr (by linarith only [l]))
    have e := compare a h t p (by rwa [show period G - 1 + m + 1 = m+period G by omega]) u q
    linarith only [decay d b l n,j,amplitude b,e]
  rw [Circuit.testRadius,sub_le_comm,le_div_iff₀ (by positivity)] at b
  have m₀ : (k:ℝ) ≤ m+1 := by exact_mod_cast (Nat.le_succ_of_le y)
  linarith only [b,j,mul_le_mul_of_nonneg_right m₀ (sub_nonneg.mpr w.le)]

public theorem budget (G : ↑components) (w : ‖z‖ < 1) (l : 1/32 ≤ ‖z‖)
    (p : 0 < R) (s : Schottky.clear (Dirichlet.g G z) R n)
    (u : c ∉ attracting) (q : dist c (Dirichlet.g G z) ≤ R/200000000) :
    Crowd.times n G*(1-‖z‖) ≤ 6001*(1+Real.log (n+1)) := by
  have j := Real.log_nonneg (show (1:ℝ) ≤ n+1 by simp)
  unfold Crowd.times
  rcases Nat.eq_zero_or_pos (n/period G) with h|h
  · rw [h,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have d : k*period G + period G ≤ n := by
    rw [← Nat.succ_mul,← h]
    exact Nat.div_mul_le_self n (period G)
  have y := depth (m:=k*period G) rfl w l p
    (fun a t i e ↦ s a t i (e.trans_le d)) u q
  have m : ((k*period G:ℕ):ℝ) + 1 ≤ n+1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.le_of_add_right_le d) 1
  rw [h,Nat.cast_succ]
  linarith only [j,y,l,Real.log_le_log (by positivity) m]

end Horizon

end
end MandelbrotArea.Periods.Surgery
