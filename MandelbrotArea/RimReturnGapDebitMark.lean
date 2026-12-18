module

public import MandelbrotArea.RimReturnGapDebitPower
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
# A zero much nearer to the chart center than the critical value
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
namespace ProjectionRate
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

open scoped ComplexConjugate

public lemma mark_scaled (a : AnalyticOnNhd ℂ f Renorm.disk) (e : InjOn f Renorm.disk)
    (q : 0 < r) (t : r ≤ 1) (v : 4*‖f 0‖ < r*‖deriv f 0‖) :
    ∃ w ∈ Renorm.disk, ‖w‖ < r ∧ f w = 0 := by
  let h := fun z : ℂ ↦ (r:ℂ)*z
  have U (z : ℂ) (l : z ∈ Renorm.disk) : ‖h z‖ < r := by
    rw [show h z = _ * _ from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg q.le]
    exact mul_lt_of_lt_one_right q (mem_ball_zero_iff.mp l)
  have Z : MapsTo h Renorm.disk Renorm.disk := fun z l ↦
    mem_ball_zero_iff.mpr ((U z l).trans_le t)
  have k (z : ℂ) : HasDerivAt h (r:ℂ) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (r:ℂ))
  have G : AnalyticOnNhd ℂ (f ∘ h) Renorm.disk :=
    fun _ l ↦ (a _ (Z l)).comp (analyticAt_const.mul analyticAt_id)
  have D : InjOn (f ∘ h) Renorm.disk := fun _ l _ x d ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr q.ne') (e (Z l) (Z x) d)
  have m : 0 ∈ ball ((f ∘ h) 0) (‖deriv (f ∘ h) 0‖/4) := by
    rw [mem_ball,dist_zero_left,deriv_comp _ (a _ (Z origin)).differentiableAt
      (k _).differentiableAt,(k _).deriv,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg q.le,comp_apply,show h 0 = 0 by simp [h]]
    linarith only [v]
  obtain ⟨w,l,u⟩ := koebe_quarter G D m
  exact ⟨_,Z l,U _ l,u⟩

public lemma close (v₀ : ‖v‖ < 1) (w₀ : ‖w‖ ≤ ‖v‖/16) :
    ‖mobius v w‖ ≤ 2*‖v‖ := by
  have e : ‖w‖ < 1 := by linarith only [v₀,w₀]
  have L : 3/4 ≤ ‖1-conj v*w‖ := by
    have H := norm_sub_norm_le (1:ℂ) (conj v*w)
    rw [norm_one,norm_mul,Complex.norm_conj] at H
    linarith only [H,w₀,v₀,mul_le_of_le_one_left (norm_nonneg w) v₀.le]
  rw [mobius_def,norm_div,div_le_iff₀ (norm_mobius_denom_pos v₀ e)]
  linarith only [norm_sub_le v w,w₀,mul_le_mul_of_nonneg_left L (norm_nonneg v),norm_nonneg v]

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
