module

public import MandelbrotArea.RimReturnGapLocalChain
public import MandelbrotArea.RescalePathInjective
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
# Local injectivity at the endpoint with the truncated derivative condition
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

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

public lemma inject (u : AnalyticOnNhd ℂ f univ) (p : 0 < R) (q : 0 < r)
    (y : Real.exp 10 ≤ A) (t : Control f a R r A)
    (w : ∀ z ∈ closedBall a R, Test f z R r A A) :
    InjOn f (ball a (Growth.step*R/(2*(Growth.distortion A + 1)))) := by
  have e := large_one y
  have l := one_pos.trans_le e
  have j := w a (mem_closedBall_self p.le) (t.raise q
    (le_self_pow₀ e (by decide : (3:ℕ) ≠ 0)))
  have k := Growth.lower e p q t j
  have D : 0 < ‖deriv f a‖ := pos_of_mul_pos_right (q.trans_le k) (by positivity)
  refine Growth.small_inj u (by unfold Growth.distortion;positivity)
    (mul_pos step_pos p) D ?_
  intro z m
  apply le_of_mul_le_mul_left _ p
  unfold Growth.distortion
  linarith only [(advance u p q y t w (mem_ball.mp m).le).2,
    mul_le_mul_of_nonneg_left k (show 0 ≤ 3*A^2 by positivity)]

public theorem transport_inj (K : ℝ) (q : 0 < ε) (t : Real.exp 10 ≤ A) :
    ∃ B α : ℝ, A ≤ B ∧ 0 < α ∧ ∀ {f : ℂ → ℂ} {S : Set ℂ} {a x : ℂ} {r d : ℝ},
      AnalyticOnNhd ℂ f univ → 0 < r → 0 < d → x ≠ a →
      (∀ z ∈ S, dist z a ≤ K*d) → Growth.Crossing S (Growth.step * (ε*d)) a x →
      Control f a (ε*d) r A →
      (∀ z ∈ S, ∀ y ∈ closedBall z (ε*d), Test f y (ε*d) r A B) →
      InjOn f (ball x (α*d)) := by
  obtain ⟨B,h,j⟩ := transport K q t
  have a' := one_pos.trans_le (large_one (t.trans h))
  have o : 0 ≤ Growth.distortion B := by unfold Growth.distortion;positivity
  refine ⟨B,Growth.step*ε/(2*(Growth.distortion B+1)),h,by have := Growth.step_pos; positivity,?_⟩
  intro f S a x r d l m v e w u p g
  have R := mul_pos q v
  have X := j l m v w u p g
  rw [div_mul_eq_mul_div,mul_assoc]
  exact inject l R m (t.trans h) X (fun _ b ↦
    (g x (u.end_mem e) _ b).adjust m R h a'.le le_rfl)

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
