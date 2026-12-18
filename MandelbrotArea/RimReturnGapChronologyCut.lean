module

public import MandelbrotArea.RimReturnGapChronologyBranch
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Single-point deletion with both linear and quadratic bounds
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
variable {a₀ : ℂ} {I : Finset ℕ}
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public structure Bypass (v : ℂ) (φ : ℂ → ℂ) : Prop extends Pointed φ where
  inj : InjOn φ Renorm.disk
  omits : v ∉ φ '' Renorm.disk
  low : ‖v‖ ≤ 2 * ‖deriv φ 0‖
  loss : 1 - ‖deriv φ 0‖ ≤ 4*(1-‖v‖)^2

public theorem bypass (p : 0 < ‖v‖) (u : ‖v‖ < 1) : ∃ φ, Bypass v φ := by
  rcases le_total (1/2:ℝ) ‖v‖ with q|q
  · obtain ⟨φ,e⟩ := Univalent.Cut.trim q u
    refine ⟨φ,⟨e.sheet.ana,e.into,e.zero⟩,e.sheet.inj,?_,
      by linarith only [e.lower,u],by linarith only [e.loss,sq_nonneg (1-‖v‖)]⟩
    rintro ⟨z,m,k⟩
    have H := e.avoids _ m
    rw [k,dist_self] at H
    linarith only [H,u]
  let φ : ℂ → ℂ := fun z ↦ v*z
  have H (z) (l : z ∈ Renorm.disk) : ‖φ z‖ < ‖v‖ := by
    rw [show φ z = v*z from rfl,norm_mul]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp l)
  have E : deriv φ 0 = v := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul v).deriv
  refine ⟨φ,⟨analyticOnNhd_const.mul analyticOnNhd_id,
    fun z l ↦ mem_ball_zero_iff.mpr ((H z l).trans u),by simp [φ]⟩,
    fun _ _ _ _ h ↦ mul_left_cancel₀ (norm_pos_iff.mp p) h,?_,?_,?_⟩
  · rintro ⟨z,m,k⟩
    exact (H z m).ne (congrArg norm k)
  · rw [E];linarith only [p]
  rw [E]
  nlinarith only [q]

public lemma bypass_growth (a : 0 < A) (c : 0 ≤ C)
    {x y : ℝ} (u : 0 ≤ x) (e : y*B = x)
    (l : A ≤ 2*B) (d : 1-B ≤ 4*(1-A)^2)
    (m : x*(1-A)^2 ≤ 4*C*A) : y ≤ x+32*C := by
  apply le_of_mul_le_mul_right _ (show 0 < B by linarith only [a,l])
  linarith only [e,m,mul_le_mul_of_nonneg_left d u,mul_le_mul_of_nonneg_left l c]

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
