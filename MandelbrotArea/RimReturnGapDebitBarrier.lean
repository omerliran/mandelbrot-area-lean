module

public import MandelbrotArea.RimReturnGapDebitMove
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
# A bounded iterate excludes large terminal charts over a shorter interval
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

public theorem barrier (s : c ∉ attracting)
    (t : Strip c n l R g) (p : l < n) (d : n-l ≤ j+1)
    (q : ‖critical l c‖ ≤ A*‖critical n c‖)
    (k : 1 ≤ K) (h : Crowd.Bounded c n j ((3*A)^2) K) :
    ‖deriv (Chronology.terminal c n l g) 0‖ ≤ 16*(2*K+1)*‖critical n c‖ := by
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have o := one_pos.trans_le k
  let m := j-(n-l-1)
  obtain ⟨v,V,H⟩ := PhaseHull.no_disk s (mul_pos o r) m
  let F := Chronology.terminal c n l g
  have U : AnalyticOnNhd ℂ (fun z ↦ F z - v) Renorm.disk :=
    fun _ e ↦ (t.final_ana _ e).sub analyticAt_const
  have W : InjOn (fun z ↦ F z - v) Renorm.disk :=
    fun _ e _ f h ↦ t.simple e f (sub_left_injective h)
  by_contra! x
  have E : 4*‖F 0 - v‖ < 1/4*‖deriv (fun z ↦ F z - v) 0‖ := by
    have y := norm_sub_le (F 0) v
    rw [show F 0 = critical n c from t.final_value] at y ⊢
    rw [deriv_sub_const]
    unfold F
    linarith only [x,y,V]
  obtain ⟨z,_,u,e⟩ := mark_scaled U W (by norm_num) (by norm_num) E
  have G := (quarter t p u).trans (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 3))
  rw [← mul_assoc] at G
  have M : quad c (g z) ∈ closedBall c ((3*A)^2 * ‖critical n c‖^2) := by
    rw [mem_closedBall,quad,dist_eq_norm,add_sub_cancel_right,norm_pow,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) G _
  apply H.not_ge
  rw [← show F z = v from sub_eq_zero.mp e]
  change ‖(quad c)^[m] ((quad c)^[n-l] (g z))‖ ≤ _
  rw [← iterate_add_apply,show m+(n-l) = j+1 by unfold m;omega,iterate_succ_apply]
  exact h _ M

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
