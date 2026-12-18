module

public import MandelbrotArea.SurgeryFlowDecay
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
# Comparing two multiplier depths in a single parameter neighborhood
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Flow

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


public lemma compare (a : Horizon.Anchor x y n m B) (v : 0 < m) (b : 1 ≤ B)
    (p : 0 < R) (s : Schottky.clear x R (n+m+1)) (q : dist c x ≤ R/200000000) :
    -Real.log ‖dyn x m‖ ≤ -3*Real.log ‖dyn c m‖ + 12*(9+Real.log B) := by
  have j : c ∈ closedBall x ((1/2)*safe R) := mem_closedBall.mpr (by
    unfold safe; linarith only [q])
  have e (z) (w : z ∈ ball x (safe R)) : dyn z m ≠ 0 :=
    dyn_before_return (fun i l ↦ s z (safe_sub p w) i (by omega))
  have t := Terminal.harnack (safe_pos p) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (fun z _ ↦ dyn_analytic z m) e
    (fun _ h ↦ (Horizon.uniform a v b p s h).trans_lt (Horizon.cap b)) j
  have h := one_pos.trans_le b
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at t
  norm_num at t
  linarith only [t,Real.log_le_sub_one_of_pos (show 0 < (10:ℝ) by norm_num)]

public lemma force (p : 0 < τ) (b : τ ≤ 1)
    (u : t + k*τ/2 ≤ 63-2*Real.log τ)
    (v : -t ≤ -3*s + 12*(9+Real.log ((32/τ)^7)))
    (h : -s ≤ 25*k*(τ/512) + 111 - 50*Real.log (τ/512)) :
    k*τ ≤ 8192*(1-Real.log τ) := by
  rw [Real.log_pow,Real.log_div (by norm_num) p.ne',show (32:ℝ) = 2^5 by norm_num,
    Real.log_pow] at v
  rw [Real.log_div p.ne' (by norm_num),show (512:ℝ) = 2^9 by norm_num,Real.log_pow] at h
  norm_num at v h
  linarith only [v,h,u,Real.log_nonpos p.le b,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

public theorem weight (G : ↑components) (w : ‖z‖ < 1) (l : 1/32 ≤ ‖z‖)
    (p : 0 < R) (s : Schottky.clear (Dirichlet.g G z) R (k*period G+period G))
    (u : c ∉ attracting) (q : dist c (Dirichlet.g G z) ≤ R/200000000) :
    k*(1-‖z‖) ≤ 8192*(1-Real.log (1-‖z‖)) := by
  have t := sub_pos.mpr w
  have b := sub_le_self (1:ℝ) (norm_nonneg z)
  rcases Nat.eq_zero_or_pos k with v|v
  · rw [v,Nat.cast_zero,zero_mul]
    linarith only [Real.log_nonpos t.le b]
  have j := period_pos G
  have n : dyn (Dirichlet.g G z) (k*period G) ≠ 0 :=
    dyn_before_return (fun i h ↦ s _ (mem_ball_self p) i (by omega))
  obtain ⟨y,h,r,e,d⟩ := move G u w
  obtain ⟨a,o⟩ := Horizon.anchor G w l k
  have m : 1 ≤ (32/(1-‖z‖))^7 := one_le_pow₀
    ((one_le_div t).mpr (by linarith only [b]))
  have g := compare o (Nat.mul_pos v j) m p
    (by rwa [show period G - 1 + k*period G + 1 = k*period G+period G by omega]) (d.trans q)
  have y₀ := reverse G r h k
  rw [e] at y₀
  exact force t b (decay G w k n) g y₀

end Flow

end
end MandelbrotArea.Periods.Surgery
