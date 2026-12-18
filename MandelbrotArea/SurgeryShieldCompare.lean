module

public import MandelbrotArea.SurgeryShieldCost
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
# Comparison of normalized slopes at nearby multiplier depths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


public theorem data (G : ↑components) (w : ‖z‖ < 1) (l : 1/2 ≤ ‖z‖)
    (p : 0 < R) (s : Schottky.clear (Dirichlet.g G z) R n)
    (a : (6*k+1)*period G ≤ n) (t : 8 ≤ k*(1-‖z‖)) :
    ∃ j f, Schottky.Pull (Dirichlet.g G z) R j f ∧
      AnalyticOnNhd ℂ (response (period G*(4*k)) (period G*k) f) (ball (Dirichlet.g G z) R) ∧
      (∀ x ∈ ball (Dirichlet.g G z) R, response (period G*(4*k)) (period G*k) f x ≠ 0) ∧
      ∀ x ∈ ball (Dirichlet.g G z) (safe R),
        ‖response (period G*(4*k)) (period G*k) f x‖ < budget (1-‖z‖) := by
  obtain ⟨u,r,d,h,j⟩ := phase G w
  obtain ⟨y,v,e⟩ := witness d (by rwa [h]) (k:=k) (by rwa [h])
  rw [h,← j] at e
  have L := sub_pos.mpr w
  have B := sub_le_self (1:ℝ) (norm_nonneg z)
  have f₀ := factor_large L B
  have m₀ : 0 < k := by
    by_contra! r
    rw [Nat.eq_zero_of_le_zero r,Nat.cast_zero,zero_mul] at t
    norm_num at t
  have J : 0 < period G*(4*k) := mul_pos (period_pos _) (by positivity)
  have A : period G*(4*k)+period G*k+(period G+period G*k) ≤ n :=
    (le_of_eq (by ring)).trans a
  obtain ⟨i,_,f,E,H,D,Y⟩ := extension p s J A e
    (by linarith only [one_le_pow₀ (n:=2) f₀]) (by linarith only [loss_large f₀])
  exact ⟨i,f,E,H,D,fun x hx ↦ (Y x hx).trans_lt (bound L B)⟩

public lemma log_lower (h : 1/2 ≤ r) (m : r < 1) : -Real.log r ≤ 2*(1-r) := by
  have p : 0 < r := by linarith only [h]
  have y := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at y
  apply y.trans
  apply le_of_mul_le_mul_left _ p
  rw [mul_sub,mul_inv_cancel₀ p.ne']
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr m.le)]

public lemma compare (h : 1/2 ≤ r) (m : r < 1)
    (a : |A-k*Real.log r| ≤ 7) (q : 0 ≤ s) (v : s ≤ 1/1000)
    (e : k*(1-r)/2 ≤ 14+C-A)
    (j : |C-A| ≤ 8*s*(Real.log (budget (1-r))-A)) :
    k*(1-r) ≤ 35+50*s*Real.log (1-Real.log (1-r)) := by
  have b := log_bound (sub_pos.mpr m) (sub_le_self _ (show 0 ≤ r by linarith only [h]))
  have y := mul_le_mul_of_nonneg_left (log_lower h m) (Nat.cast_nonneg (α:=ℝ) k)
  have t := (abs_le.mp a).1
  have u := mul_le_mul_of_nonneg_left (show Real.log (budget (1-r))-A ≤
    331+3*Real.log (1-Real.log (1-r))+2*(k*(1-r)) by linarith only [b,y,t]) q
  have L := Real.log_nonneg (show 1 ≤ 1-Real.log (1-r) by
    linarith only [Real.log_nonpos (sub_nonneg.mpr m.le)
      (sub_le_self 1 (show 0 ≤ r by linarith only [h]))])
  have i := mul_le_mul_of_nonneg_right v (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
    (sub_nonneg.mpr m.le))
  linarith only [e,(abs_le.mp j).2,u,i,v,mul_nonneg q L]

end Shield

end
end MandelbrotArea.Periods.Surgery
