module

public import MandelbrotArea.SurgeryShieldClearance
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
# Separated precritical points at the scale of a late return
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


public lemma pair (a : ReturnJet.Phase c p n) (h : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (o : dist y p ≤ ‖p‖) :
    let B := factor (1-‖mulAt c p (n+1)‖)
    ∃ w, ∃ j ≤ n+1, (quad c)^[j] w = 0 ∧
      ‖p‖ ≤ 2*B*dist w y ∧ dist w y ≤ 3*B*‖p‖ := by
  intro B
  obtain ⟨w,t,v,r⟩ := companion a (by linarith only [h])
  have b : 1 ≤ B := factor_large (sub_pos.mpr a.multiplier_lt)
    (sub_le_self _ (norm_nonneg _))
  have q := one_pos.trans_le b
  have e : ‖y‖ ≤ 2*‖p‖ := by
    have l := dist_triangle y p 0
    rw [dist_zero_right,dist_zero_right] at l
    linarith only [o,l]
  have m := le_mul_of_one_le_left (norm_nonneg p) b
  rcases le_total ‖y‖ (dist w y) with i|i
  · have j := dist_triangle w y 0
    rw [dist_zero_right,dist_zero_right] at j
    have k := dist_triangle_right w y 0
    rw [dist_zero_right,dist_zero_right] at k
    refine ⟨w,n+1,le_rfl,t,?_,?_⟩
    · linarith only [v,mul_le_mul_of_nonneg_left
        (show ‖w‖ ≤ 2*dist w y by linarith only [i,j]) q.le]
    linarith only [r,m,e,k]
  have j := dist_triangle w y 0
  rw [dist_zero_right,dist_zero_right] at j
  refine ⟨0,0,Nat.zero_le _,rfl,?_,?_⟩
  · rw [dist_zero_left]
    linarith only [v,mul_le_mul_of_nonneg_left
      (show ‖w‖ ≤ 2*‖y‖ by linarith only [i,j]) q.le]
  rw [dist_zero_left]
  linarith only [m,e,norm_nonneg p]

public lemma comparable (b : 1 ≤ B) (p : 0 < P) (u : P ≤ 2*B*r)
    (v : r ≤ 3*B*P) (h : P ≤ 2*B*s) (k : s ≤ 2*P) :
    0 < r ∧ s ≤ 6*B^2*r ∧ r ≤ 6*B^2*s := by
  have t := one_pos.trans_le b
  have j := pos_of_mul_pos_right (p.trans_le u) (by positivity)
  have a := mul_le_mul_of_nonneg_left u t.le
  have m := mul_le_mul_of_nonneg_left h t.le
  exact ⟨j,by linarith only [a,k,mul_le_mul_of_nonneg_right b p.le,p],
    by linarith only [v,m]⟩

end Shield

end
end MandelbrotArea.Periods.Surgery
