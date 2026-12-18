module

public import MandelbrotArea.RimReturnGapInverse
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
# A duration-independent derivative estimate for returns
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

public lemma after (c x : ℂ) (n : ℕ) :
    ‖mulAt c x (n+1)‖ = ‖mulAt c (quad c x) n‖ * (2*‖x‖) := by
  rw [NeutralCycle.weight_add,mulAt_step c x 0,show mulAt c x 0 = 1 from rfl]
  simp [point]

public theorem travel (s : NoShort c (n+1)) (p : 0 < d) (r : 0 < R)
    (a : ‖y‖ + d ≤ 2*R) (b : ‖x‖ ≤ R) (e : (quad c)^[n+1] x = y)
    (u : ∀ j < n, R ≤ ‖(quad c)^[j+1] x‖ ∧ d ≤ dist ((quad c)^[j+1] x) y) :
    d ≤ 36*price*R^2*‖mulAt c (quad c x) n‖ ∧
      ‖x‖*d ≤ 18*price*R^2*‖mulAt c x (n+1)‖ := by
  rw [iterate_succ_apply] at e
  have w := derivative s p r a e (fun j l ↦ by rw [← iterate_succ_apply];exact u j l)
  have H : dist (quad c x) c ≤ R^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg x) b 2
  have k : d ≤ 36*price*R^2*‖mulAt c (quad c x) n‖ := by
    linarith only [w,mul_le_mul_of_nonneg_left H
      (mul_nonneg price_pos.le (norm_nonneg (mulAt c (quad c x) n)))]
  refine ⟨k,?_⟩
  rw [after]
  linarith only [mul_le_mul_of_nonneg_left k (norm_nonneg x)]

/-- A first visit to the open disk of radius R, starting inside its
closure. This estimate loses exactly one power of the endpoint gap. -/
public theorem first_return (s : NoShort c (n+1)) (r : 0 < R)
    (b : ‖x‖ ≤ R) (e : (quad c)^[n+1] x = y) (k : ‖y‖ < R)
    (u : ∀ j < n, R ≤ ‖(quad c)^[j+1] x‖) :
    R-‖y‖ ≤ 36*price*R^2*‖mulAt c (quad c x) n‖ ∧
      ‖x‖*(R-‖y‖) ≤ 18*price*R^2*‖mulAt c x (n+1)‖ := by
  refine travel s (sub_pos.mpr k) r (by linarith only [r]) b e ?_
  intro j l
  have d := dist_triangle ((quad c)^[j+1] x) y 0
  rw [dist_zero_right,dist_zero_right] at d
  exact ⟨u j l,by linarith only [u j l,d]⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
