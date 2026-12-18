module

public import MandelbrotArea.SurgeryFlowCompare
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
# A first-center estimate with logarithmic multiplier loss alone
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


public lemma budget (G : ↑components) (w : ‖z‖ < 1) (l : 1/32 ≤ ‖z‖)
    (p : 0 < R) (s : Schottky.clear (Dirichlet.g G z) R n)
    (u : c ∉ attracting) (q : dist c (Dirichlet.g G z) ≤ R/200000000) :
    (n+1:ℝ)*(1-‖z‖) ≤ 8194*(1-Real.log (1-‖z‖))*period G := by
  have h : (n+1:ℝ) ≤ period G * (Crowd.times n G + 1) := by
    unfold Crowd.times
    exact_mod_cast Nat.lt_mul_div_succ n (period_pos G)
  have j := Real.log_nonpos (sub_nonneg.mpr w.le) (sub_le_self 1 (norm_nonneg z))
  have t : (Crowd.times n G+1)*(1-‖z‖) ≤ 8194*(1-Real.log (1-‖z‖)) := by
    unfold Crowd.times
    rcases Nat.eq_zero_or_pos (n/period G) with d|d
    · rw [d,Nat.cast_zero]
      linarith only [l,j]
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
    have f : k*period G + period G ≤ n := by
      rw [← Nat.succ_mul,← e]
      exact Nat.div_mul_le_self n (period G)
    have y := weight G w l p (k:=k) (fun a t i v ↦ s a t i (v.trans_le f)) u q
    rw [e,Nat.cast_succ]
    linarith only [y,l,j]
  rw [mul_comm _ (period G:ℝ)]
  apply (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr w.le)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)

public theorem period_bound {H : ↑components} (d : Horizon.First c R H) (u : c ∉ attracting)
    (p : 0 < R) (w : ‖z‖ < 1) (h : dist (Dirichlet.g G z) c ≤ R) :
    period H*(1-‖z‖) ≤ 8194*(1-Real.log (1-‖z‖))*period G := by
  rcases le_or_gt (dist c (central G).val) (2*R) with a|a
  · have l : (period H:ℝ) ≤ period G := by
      exact_mod_cast d.earliest G (by linarith only [a,p])
    have j := Real.log_nonpos (sub_nonneg.mpr w.le) (sub_le_self 1 (norm_nonneg z))
    apply (mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self 1 (norm_nonneg z))).trans
    exact l.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [j]))
  have r := Horizon.clear_before (n:=period H - 1) h (fun V v ↦ by
    have k := d.earliest _ v
    have y := period_pos H
    omega)
  have t := budget G w (Crowd.center_half u G h a) (show (0:ℝ) < 200000000*R by positivity)
    r u (by rw [dist_comm]; linarith only [h])
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (period_pos H)] at t
  exact t

public theorem center (u : c ∉ attracting) (p : 0 < R) (w : ‖z‖ < 1)
    (h : dist (Dirichlet.g G z) c ≤ R) :
    ∃ H : ↑components, Horizon.First c R H ∧
      period H * (1-‖z‖) ≤ 8194*(1-Real.log (1-‖z‖))*period G := by
  obtain ⟨H,v⟩ := Horizon.first (Horizon.some_center u w p h)
  exact ⟨H,v,period_bound v u p w h⟩

end Flow

end
end MandelbrotArea.Periods.Surgery
