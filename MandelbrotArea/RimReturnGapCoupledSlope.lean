module

public import MandelbrotArea.RimReturnGapRotorParabolic
public import MandelbrotArea.RescaleCrossingGrowth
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
# The derivative cost at the common suffix of a marked and a matched orbit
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

namespace Coupled
open Rescaling Rescaling.Span
variable {θ σ μ δ : ℝ}

@[expose] public def cost (T η : ℝ) :=
  8192*T*((8192*stretch (1-η)^2)/η^4)/η^4

public lemma cost_pos (v : 0 < T) (p : 0 < η) (q : η < 1) : 0 < cost T η := by
  have E := one_pos.trans_le (stretch_one p q)
  unfold cost
  positivity

public theorem suffix (M : Matched c y k L η) (h : Guided c n k L η)
    (p : j < k) (q : ‖critical j c‖ ≤ T*L) (v : 0 < T) :
    ‖dyn c (j+1)‖ * ‖mulAt c ((quad c)^[j] y) (k-j)‖ ≤ cost T η := by
  have a := h.small
  have E : ‖dyn c (j+1)‖ = 2*‖critical j c‖ * ‖dyn c j‖ := by
    change ‖mulAt c c (j+1)‖ = _
    rw [mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,critical_eq]
    rfl
  have J : ‖mulAt c y k‖ =
      ‖mulAt c ((quad c)^[j] y) (k-j)‖ * ‖mulAt c y j‖ := by
    have U := NeutralCycle.weight_add c y (k-j) j
    rw [Nat.sub_add_cancel p.le] at U
    rw [U,norm_mul]
    rfl
  have S := M.slope h
  rw [J] at S
  have D : η^4*‖dyn c (j+1)‖ ≤ 8192*T*L*‖mulAt c y j‖ := by
    rw [E]
    linarith only [mul_le_mul_of_nonneg_left (M.slopes j p.le).1 (mul_pos v h.pos).le,
      mul_le_mul_of_nonneg_right q (show 0 ≤ η^4*‖dyn c j‖ by positivity)]
  rw [cost,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left S v.le,
    mul_le_mul_of_nonneg_right D (norm_nonneg (mulAt c ((quad c)^[j] y) (k-j)))]

public lemma same (q : quad c x = quad c y) (p : 0 < i) :
    ‖mulAt c x i‖ = ‖mulAt c y i‖ := by
  have w : x^2 = y^2 := add_right_cancel q
  have V : ‖x‖ = ‖y‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp w with e|e
    · rw [e]
    rw [e,norm_neg]
  rw [show i=i-1+1 by omega,Gap.after,Gap.after,q,V]

public theorem together (M : Matched c y k L η) (h : Guided c n k L η)
    (p : j < k) (q : ‖critical j c‖ ≤ T*L) (v : 0 < T)
    (u : (quad c)^[j+1] x = (quad c)^[j+1] y) :
    ‖dyn c (j+1)‖ * ‖mulAt c ((quad c)^[j] x) (k-j)‖ ≤ cost T η := by
  rw [iterate_succ_apply',iterate_succ_apply'] at u
  rw [same u (Nat.sub_pos_of_lt p)]
  exact suffix M h p q v

end Coupled

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
