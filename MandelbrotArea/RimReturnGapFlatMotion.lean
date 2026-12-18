module

public import MandelbrotArea.RimReturnGapFlatContact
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
# Two nearby parameter contacts determine nearby dynamical points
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

public theorem Scene.motion (s : Scene c n k L η A R Y) (w : Close c k R r Y)
    (H : Core c R r D B) (p : dist a c + D ≤ r) (h : Pull c R k X)
    (e : X a = a) (v : d ≤ 1) (l : 4*separationCost A B*dist x a ≤ d*D) :
    dist (X x) x ≤ d*dist (Y x) x := by
  let C := separationCost A B
  have o := H.pos
  have t : 1 ≤ C := separationCost_one s.pos
  have J : 2*dist x a ≤ D := by
    change 4*C*dist x a ≤ d*D at l
    linarith only [mul_le_mul_of_nonneg_right t (dist_nonneg (x:=x) (y:=a)),
      l,mul_le_mul_of_nonneg_right v o.le,dist_nonneg (x:=x) (y:=a)]
  have K : x ∈ ball a D := mem_ball.mpr (by linarith only [J,o])
  have V : ball a D ⊆ closedBall c r := (ball_subset_ball' (by
    linarith only [p] : D+dist a c ≤ r)).trans ball_subset_closedBall
  have U : ball a D ⊆ ball c R := fun _ y ↦ H.inside (V y)
  let F (z : ℂ) := (X z-Y z)/(z-Y z)
  have f : AnalyticOnNhd ℂ F (ball a D) := ((h.ana.mono U).fun_sub (s.pull.ana.mono U)).div
    (analyticOnNhd_id.fun_sub (s.pull.ana.mono U))
    (fun _ y ↦ sub_ne_zero.mpr (SignCross.diagonal_free s.apart (U y)).symm)
  have E : F a = 1 := by
    unfold F
    rw [e,div_self (sub_ne_zero.mpr (SignCross.diagonal_free s.apart (U (mem_ball_self o))).symm)]
  have G (z) (m : z ∈ ball a D) : (F z-1).re ≤ C := by
    have A : ‖F z‖ ≤ C := by
      unfold F
      rw [norm_div,← dist_eq_norm,← dist_eq_norm,div_le_iff₀
        (dist_pos.mpr (SignCross.diagonal_free s.apart (U m)).symm)]
      exact s.contact w H (V (mem_ball_self o)) h e (V m)
    rw [Complex.sub_re,Complex.one_re]
    linarith only [A,Complex.re_le_norm (F z)]
  have P := Visits.from_real o (one_pos.trans_le t) (f.fun_sub analyticOnNhd_const)
    (sub_eq_zero.mpr E) G K
  rw [dist_comm] at P
  have B₀ : 0 ≤ d := nonneg_of_mul_nonneg_left
    ((show 0 ≤ 4*C*dist x a by have := one_pos.trans_le t; positivity).trans l) o
  have Q : ‖F x-1‖ ≤ d := P.trans ((div_le_iff₀ (by linarith only [J,o])).mpr (by
    change 4*C*dist x a ≤ d*D at l
    linarith only [l,mul_le_mul_of_nonneg_left J B₀]))
  have y := (SignCross.diagonal_free s.apart (U K)).symm
  unfold F at Q
  rw [div_sub_one (sub_ne_zero.mpr y),sub_sub_sub_cancel_right,norm_div,
    ← dist_eq_norm,← dist_eq_norm,div_le_iff₀ (dist_pos.mpr y),dist_comm x (Y x)] at Q
  exact Q

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
