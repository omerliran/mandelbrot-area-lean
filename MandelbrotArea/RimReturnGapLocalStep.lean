module

public import MandelbrotArea.RimReturnGapLocalSlope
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
# One step using bounds restricted by the value and derivative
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

/-- The derivative floor is needed at points where both the value
and the derivative stay within the cutoff. -/
@[expose] public def Test (f : ℂ → ℂ) (z : ℂ) (R r A B : ℝ) :=
  Control f z R r (B^3) → Floor f z R r A

public theorem normalize (u : AnalyticOnNhd ℂ f univ) (p : 0 < R) (q : 0 < r)
    (y : Real.exp 10 ≤ A) (t : Control f a R r A)
    (w : ∀ z ∈ closedBall a R, Test f z R r A A) :
    Capped (zoom f a R (A^2*r)) 0 (Real.log A) := by
  have v := large_one y
  have l := one_pos.trans_le v
  have d : 0 < A^2*r := by positivity
  refine ⟨(Real.le_log_iff_exp_le l).mpr y,zoom_ana u,?_,?_,?_⟩
  · rw [zoom_value d,mul_zero,add_zero,div_le_one d]
    exact t.1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ v (by decide : 2 ≠ 0)) q.le)
  · rw [zoom_slope u p d,mul_zero,add_zero,Real.exp_neg,Real.exp_log l,div_le_iff₀ d]
    exact t.2.trans_eq (by field_simp)
  intro z m g
  have h : ‖deriv (zoom f a R (A^2*r)) z‖ ≤ 1 := m.2
  rw [zoom_value d,div_le_iff₀ d] at g
  rw [zoom_slope u p d,div_le_one d] at h
  have s : Control f (a+R*z) R r (A^3) := by
    constructor
    · linarith only [g,mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos l) d.le,d]
    linarith only [h,mul_le_mul_of_nonneg_right v d.le]
  rw [zoom_value d,zoom_slope u p d]
  exact adjust v q p (w _ (zoom_disk p m.1) s) (norm_nonneg _)

public theorem advance (u : AnalyticOnNhd ℂ f univ) (p : 0 < R) (q : 0 < r)
    (y : Real.exp 10 ≤ A) (t : Control f a R r A)
    (w : ∀ z ∈ closedBall a R, Test f z R r A A) (e : dist x a ≤ Growth.step*R) :
    Control f x R r (3*A^2) := by
  have l := one_pos.trans_le (large_one y)
  have d : 0 < A^2*r := by positivity
  have h := normalize u p q y t w
  obtain ⟨z,v,j⟩ := zoom_point p e
  have v' := h.bounded v
  have k := h.slope v
  rw [zoom_value d,j,div_le_iff₀ d] at v'
  rw [zoom_slope u p d,j,div_lt_iff₀ d] at k
  exact ⟨by linarith only [v'],by linarith only [k,d]⟩

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
