module

public import MandelbrotArea.RimReturnGapLocalCap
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
# Uniform control from a bounded target derivative floor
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

namespace Capped
variable (hc : Capped f c A)
include hc

public lemma high : A ≤ -Real.log ‖deriv f c‖ := by
  have u := Real.log_le_log (hc.pos hc.center) hc.initial
  rw [Real.log_exp] at u
  linarith only [u]

public lemma cap (v : z ∈ zone f c A) :
    -Real.log ‖deriv f z‖ ≤ 5*A+‖f z‖ := by
  have t : 0 < 1+‖f z‖ := by positivity
  have e := Real.log_le_log (Real.exp_pos _) (hc.product z v.1 v.2)
  rw [Real.log_exp,Real.log_mul (hc.pos v).ne' t.ne'] at e
  linarith only [e,Real.log_le_sub_one_of_pos t]

public theorem slope (v : dist x c ≤ Rescaling.Growth.step) : ‖deriv f x‖ < 2 := by
  by_contra! t
  obtain ⟨g,n,d⟩ := Rescaling.Growth.obstacle hc.ana hc.center.1 step_pos v t
  obtain ⟨z,i,b,w⟩ := hc.boundary d (A/(64*n))
  have a : 0 < A := by linarith only [hc.large]
  have e := pow_le_pow_left₀ (norm_nonneg _) hc.value 2
  have q := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp i.1.1) 2
  simp only [Rescaling.Growth.score,dist_self] at b
  rcases w with y | y
  · have u := weigh a d.count (d.far hc.center.1 i.1 y)
    linarith only [b,q,e,hc.high,hc.cap i,u,hc.large,sq_nonneg (‖f z‖-1/2)]
  have u := weigh a d.count (d.near hc.center.1 i.1)
  rcases y with y | y
  · rw [y,Real.log_one] at b
    linarith only [b,q,e,hc.high,u,hc.large,sq_nonneg ‖f z‖]
  have Y := hc.cap i
  rw [y] at b Y
  linarith only [b,q,e,hc.high,Y,u,hc.large,mul_le_mul_of_nonneg_left hc.large a.le]

public lemma bounded (v : dist x c ≤ Rescaling.Growth.step) : ‖f x‖ ≤ 3 := by
  have t : ‖f x - f c‖ ≤ 2 * ‖x - c‖ :=
    (convex_closedBall c Rescaling.Growth.step).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hc.ana z (mem_univ _)).differentiableAt)
      (fun _ m ↦ (hc.slope (mem_closedBall.mp m)).le)
      (mem_closedBall_self step_pos.le) (mem_closedBall.mpr v)
  rw [← dist_eq_norm x c] at t
  linarith only [t,v,hc.value,Growth.step_small,norm_sub_norm_le (f x) (f c)]

end Capped

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
