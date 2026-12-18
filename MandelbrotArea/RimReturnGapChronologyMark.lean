module

public import MandelbrotArea.RimReturnGapChronologyLower
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# A zero on the pullback costs radius in the projection at the critical value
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

open scoped ComplexConjugate

public lemma mark (a : AnalyticOnNhd ℂ f Renorm.disk) (e : InjOn f Renorm.disk)
    (v : 64*‖f 0‖ < ‖deriv f 0‖) :
    ∃ w ∈ Renorm.disk, ‖w‖ ≤ 1/16 ∧ f w = 0 := by
  let h := fun z : ℂ ↦ (16:ℂ)⁻¹*z
  have U (z : ℂ) (l : z ∈ Renorm.disk) : ‖h z‖ < 1/16 := by
    rw [show h z = _ * _ from rfl,norm_mul,norm_inv]
    have m := mem_ball_zero_iff.mp l
    norm_num
    linarith only [m]
  have Z : MapsTo h Renorm.disk Renorm.disk := fun z l ↦
    mem_ball_zero_iff.mpr ((U z l).trans (by norm_num))
  have k (z : ℂ) : HasDerivAt h (16:ℂ)⁻¹ z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (16:ℂ)⁻¹)
  have G : AnalyticOnNhd ℂ (f ∘ h) Renorm.disk :=
    fun _ l ↦ (a _ (Z l)).comp (analyticAt_const.mul analyticAt_id)
  have D : InjOn (f ∘ h) Renorm.disk := fun _ l _ r d ↦
    mul_left_cancel₀ (by norm_num : (16:ℂ)⁻¹ ≠ 0) (e (Z l) (Z r) d)
  have m : 0 ∈ ball ((f ∘ h) 0) (‖deriv (f ∘ h) 0‖/4) := by
    rw [mem_ball,dist_zero_left,deriv_comp _ (a _ (Z origin)).differentiableAt
      (k _).differentiableAt,(k _).deriv,norm_mul,norm_inv,comp_apply,
      show h 0 = 0 by simp [h]]
    norm_num
    linarith only [v]
  obtain ⟨w,l,t⟩ := koebe_quarter G D m
  exact ⟨_,Z l,(U _ l).le,t⟩

public lemma margin (v₀ : ‖v‖ < 1) (w₀ : ‖w‖ ≤ 1/16) :
    ‖mobius v w‖ < 1 - (1-‖v‖)/4 := by
  have e : ‖w‖ < 1 := by linarith only [w₀]
  have L : 1/2 ≤ ‖1-conj v*w‖ := by
    have H := norm_sub_norm_le (1:ℂ) (conj v*w)
    rw [norm_one,norm_mul,Complex.norm_conj] at H
    linarith only [H,w₀,mul_le_of_le_one_left (norm_nonneg w) v₀.le]
  have E : mobius v w - v = ((‖v‖^2-1:ℂ)*w)/(1-conj v*w) := by
    rw [mobius_def,div_sub' (mobius_denom_ne_zero v₀ e),← Complex.conj_mul']
    ring
  have P : ‖mobius v w - v‖ ≤ (1-‖v‖)/2 := by
    rw [E,norm_div,norm_mul,← Complex.ofReal_pow,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonpos
        (sub_nonpos.mpr (pow_le_one₀ (norm_nonneg _) v₀.le)),neg_sub,
      Complex.ofReal_one,div_le_iff₀ (norm_mobius_denom_pos v₀ e)]
    linarith only [mul_le_mul_of_nonneg_left w₀
        (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) v₀.le (n:=2))),
      mul_le_mul_of_nonneg_left L (sub_nonneg.mpr v₀.le),
      sq_nonneg (1-‖v‖),v₀]
  linarith only [P,norm_sub_norm_le (mobius v w) v,v₀]

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
