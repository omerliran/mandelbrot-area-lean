module

public import MandelbrotArea.RimReturnBarrierMany
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A bound for all contact losses, including deep contacts
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap

public theorem mass {I : Finset ℕ} {V : ℕ → ℂ} {G : ℕ → ℂ → ℂ}
    (h : Family I c G V) :
    ∑ i ∈ I, Univalent.Punctured.loss (V i) ≤ 10^23 := by
  rcases I.eq_empty_or_nonempty with rfl|m
  · rw [Finset.sum_empty]; positivity
  obtain ⟨R,p,d⟩ := h.bounded
  obtain ⟨X,f,w⟩ := h.place p d m
  have a : ∑ i ∈ I, Univalent.Punctured.loss (V i) ≤ (128*10^9:ℝ)^2 := by
    apply le_trans _ ((mul_le_mul_of_nonneg_left f.mass (sq_nonneg (128*10^9:ℝ))).trans
      (mul_one _).le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i e
    rw [← mul_pow,Univalent.Punctured.loss,Univalent.Punctured.width]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (h.inside i e).le) (by linarith only [w i e]) _
  linarith only [a]

/-- At a noncentral cut the retained derivative is bounded below
multiplicatively even when the encounter is well inside the disk. -/
public theorem remove (b : 1/128 ≤ ‖v‖) (l : ‖v‖ < 1) :
    ∃ φ, Sheet φ ∧ φ 0 = 0 ∧ MapsTo φ disk disk ∧ v ∉ φ '' disk ∧
      1 ≤ ‖deriv φ 0‖ * Real.exp (512*Univalent.Punctured.loss v) := by
  have t := Real.add_one_le_exp (512*Univalent.Punctured.loss v)
  by_cases k : 1/2 ≤ ‖v‖
  · obtain ⟨φ,F⟩ := trim k l
    refine ⟨φ,F.sheet,F.zero,F.into,?_,?_⟩
    · rintro ⟨x,a,h⟩
      have m := F.avoids _ a
      rw [h,dist_self] at m
      linarith only [m,l]
    have y := mul_le_mul_of_nonneg_left t (norm_nonneg (deriv φ 0))
    have x := mul_le_mul_of_nonneg_right F.lower (sq_nonneg (1-‖v‖))
    unfold Univalent.Punctured.loss at y ⊢
    linarith only [x,y,F.loss,sq_nonneg (1-‖v‖)]
  let φ := fun z ↦ v*z
  have a : 0 < ‖v‖ := by linarith only [b]
  have z := norm_pos_iff.mp a
  refine ⟨φ,⟨fun _ _ ↦ analyticAt_const.mul analyticAt_id,
    fun _ _ _ _ h ↦ mul_left_cancel₀ z h⟩,mul_zero _,?_,?_,?_⟩
  · intro x h
    rw [Renorm.disk,mem_ball_zero_iff]
    exact (norm_mul v x).trans_lt ((mul_lt_of_lt_one_right a (mem_ball_zero_iff.mp h)).trans l)
  · rintro ⟨x,h,p⟩
    have X := mul_left_cancel₀ z (show v*x = v*1 from p.trans (mul_one _).symm)
    rw [X] at h
    simpa using mem_ball_zero_iff.mp h
  have E : deriv φ 0 = v := by
    rw [show deriv φ 0 = _ from ((hasDerivAt_id' (0:ℂ)).const_mul v).deriv,mul_one]
  have P : 1/4 ≤ Univalent.Punctured.loss v := by
    unfold Univalent.Punctured.loss
    exact (show (1:ℝ)/4 = (1/2)^2 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) (by linarith only [not_le.mp k]) _)
  rw [E]
  linarith only [b,mul_le_mul_of_nonneg_left (show (128:ℝ) ≤
    Real.exp (512*Univalent.Punctured.loss v) by linarith only [P,t]) a.le]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
