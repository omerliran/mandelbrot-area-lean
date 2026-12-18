module

public import MandelbrotArea.LocalCubicLapDetect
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
# A two-period test and the corresponding distance exponents
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

open Surgery Punctures.Contacts

public lemma full (a : Phase x p m) (t : 512*‖mulAt x p (m+1)‖ ≤ 1)
    (e : n+1 = k*(m+1)) :
    ‖mulAt x p (m+1)‖^k ≤ 4*‖dyn x (n+1)‖ ∧
      ‖dyn x (n+1)‖ ≤ 4*‖mulAt x p (m+1)‖^k := by
  have v := distortion a 0 k
  rw [Nat.zero_add,← e,show dyn x 0 = 1 from rfl,norm_one,mul_one] at v
  have d : 1/2 ≤ (1-‖mulAt x p (m+1)‖)^2 := by
    have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 511/512)
      (show 511/512 ≤ 1-‖mulAt x p (m+1)‖ by linarith only [t]) 2
    linarith only [b]
  have f : (1+‖mulAt x p (m+1)‖)^2 ≤ 2 := by
    have b := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖mulAt x p (m+1)‖)
      (show 1+‖mulAt x p (m+1)‖ ≤ 513/512 by linarith only [t]) 2
    linarith only [b]
  have h := norm_nonneg (dyn x (n+1))
  have l := pow_nonneg (norm_nonneg (mulAt x p (m+1))) k
  constructor
  · linarith only [v.2,mul_le_mul_of_nonneg_right d l,mul_le_mul_of_nonneg_right f h]
  linarith only [v.1,mul_le_mul_of_nonneg_right d h,mul_le_mul_of_nonneg_right f l]

/-- A sufficiently small derivative with no early comparable visit
identifies one of two possible periods and its multiplier scale. -/
public theorem twice (s : c ∉ attracting) (j : Delayed x n 2) (d : Small x n 2)
    (e : critical n x ≠ 0) :
    ∃ (G : ↑components) (z : ℂ) (k : ℕ), Dirichlet.g G z = x ∧
      512*‖z‖ < 1 ∧ (k = 1 ∨ k = 2) ∧ n+1 = k*period G ∧
      ‖z‖^k ≤ 4*‖dyn x (n+1)‖ ∧ ‖dyn x (n+1)‖ ≤ 4*‖z‖^k ∧
      dist x (central G).val ^ k ≤ 4*‖dyn x (n+1)‖*(32*dist x c)^k := by
  obtain ⟨G,z,p,m,y,a,b,v,l,t⟩ := core (by decide : 0 < 2) j d
  have w : 512*‖mulAt x p (m+1)‖ ≤ 1 := by rw [b]; exact t.le
  have Q : ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ n+1 = k*(m+1) := by
    rcases two a w j e l with rfl|r
    · exact ⟨1,Or.inl rfl,by simp⟩
    exact ⟨2,Or.inr rfl,r⟩
  obtain ⟨k,u,r⟩ := Q
  have f := full a w r
  rw [b] at f
  refine ⟨G,z,k,y,t,u,by rwa [v],f.1,f.2,?_⟩
  have h := nearby s G t.le
  rw [y,mul_comm 32,mul_assoc] at h
  apply (pow_le_pow_left₀ dist_nonneg h k).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right f.1 (by positivity)

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
