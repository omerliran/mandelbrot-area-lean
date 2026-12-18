module

public import MandelbrotArea.RimReturnGapFlatHarnack
public import MandelbrotArea.RescaleFreeSlope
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
# A logarithmic estimate for the relative derivative in a free phase disk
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
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem derivative_log (p : 0 < R) (b : 0 < B)
    (a : AnalyticOnNhd ℂ f (ball x R)) (q : ∀ z ∈ ball x R, 1 < B*‖f z‖^2) :
    R * ‖deriv f x‖ ≤ 4 * Real.log (B*‖f x‖^2) * ‖f x‖ := by
  have t := mem_ball_self (x:=x) p
  have w (z) (m : z ∈ ball x R) : f z ≠ 0 := by
    intro e
    have U := q _ m
    rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at U
    norm_num at U
  obtain ⟨g,h,_,e⟩ := a.exists_log w
  have L (z) (m : z ∈ ball x R) : Real.log (B*‖f z‖^2) = Real.log B + 2*(g z).re := by
    rw [Real.log_mul b.ne' (by have := norm_pos_iff.mpr (w _ m); positivity),
      Real.log_pow,e _ m,Complex.norm_exp,Real.log_exp]
    norm_num
  let A := Real.log (B*‖f x‖^2)
  have u : 0 < A := Real.log_pos (q _ t)
  have U : AnalyticOnNhd ℂ (fun z ↦ g x - g z) (ball x R) :=
    fun _ m ↦ analyticAt_const.sub (h _ m)
  have j (z) (m : z ∈ ball x R) : (g x - g z).re ≤ A := by
    have T := Real.log_pos (q _ m)
    rw [L _ m] at T
    rw [Complex.sub_re]
    unfold A
    rw [L _ t]
    linarith only [T,show 0 < Real.log B + 2*(g x).re by rw [← L _ t];exact u]
  have Z : ball x (R/2) ⊆ ball x R := ball_subset_ball (half_le_self p.le)
  have J : MapsTo g (ball x (R/2)) (closedBall (g x) (2*A)) := by
    intro z m
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    have T := Visits.from_real p u U (sub_self _) j (Z m)
    have N : dist x z < R/2 := by rw [dist_comm];exact mem_ball.mp m
    exact T.trans ((div_le_iff₀ (by linarith only [p,N])).mpr
      (mul_le_mul_of_nonneg_left (by linarith only [N]) (by positivity)))
  have y := Complex.norm_deriv_le_div_of_mapsTo_ball (h.mono Z).differentiableOn J (half_pos p)
  rw [le_div_iff₀ (half_pos p)] at y
  have r : deriv f x = f x * deriv g x := by
    have V := (h _ t).differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq
      (f₁:=f) (eventually_nhds_iff_ball.mpr ⟨R,p,e⟩)
    rw [V.deriv,← e _ t]
  rw [r,norm_mul]
  change _ ≤ 4*A*‖f x‖
  linarith only [mul_le_mul_of_nonneg_right y (norm_nonneg (f x))]

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
