module

public import MandelbrotArea.RimReturnGapFlatNormalized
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
# Harnack control on every analytic curve in the moving phase disk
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

public lemma speed_initial (u : Y c ≠ c) (v : critical i c ≠ 0) :
    ‖speed i c (Y c) c‖^2 * ‖size i c (Y c) c‖ = ‖dyn c i‖^2*dist (Y c) c := by
  rw [size_eq,speed_eq,← critical_eq]
  have t := dist_pos.mpr u
  have q := norm_pos_iff.mpr v
  change (‖dyn c i‖ * dist (Y c) c / ‖critical i c‖)^2 *
    (‖critical i c‖^2 / dist (Y c) c) = _
  field_simp

public theorem curve (p : 0 < δ) (v : 0 < A) (q : 0 < d) (e : 0 < ε) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ} {k i : ℕ} {R : ℝ} {Y f g : ℂ → ℂ},
      Vacant c k R A d Y → i < k →
      ‖dyn c i‖^2*dist (Y c) c ≤ K → M*dist (Y c) c < ‖critical i c‖^2 →
      AnalyticOnNhd ℂ f (ball 0 (1+2*δ)) → AnalyticOnNhd ℂ g (ball 0 (1+2*δ)) →
      f 0 = c → g 0 = c → MapsTo f (ball 0 (1+2*δ)) (ball c R) →
      (∀ x ∈ ball (0:ℂ) (1+2*δ), dist (g x) (f x) ≤ 2*d*dist (Y (f x)) (f x)) →
      ‖speed i (f 1) (Y (f 1)) (g 1)‖ < ε := by
  obtain ⟨M,o,H⟩ := small p (show 0 < 2048*A by positivity) (A:=K)
    (show 0 < 4/d by positivity) e
  refine ⟨M,o,?_⟩
  intro c k i R Y f g h l b t a z F G w j
  have U := h.ana.comp a w
  have I := Rescaling.analytic_iterates a z i
  have J := analytic_weight a z i
  have y (x) (m : x ∈ ball (0:ℂ) (1+2*δ)) :
      (quad (f x))^[i] (g x) ≠ 0 := by
    have e := mul_pos q (dist_pos.mpr (h.ne _ (w m)))
    exact h.omits l (w m) (by linarith only [j x m,e])
  have L : c ∈ ball c R := F ▸ w (mem_ball_self (by positivity))
  have V : critical i c ≠ 0 := by
    simpa only [critical_eq,F,G] using y 0 (mem_ball_self (by positivity))
  apply H (F:=fun x ↦ size i (f x) (Y (f x)) (g x))
    (G:=fun x ↦ speed i (f x) (Y (f x)) (g x))
  · exact (I.fun_pow 2).div (U.fun_sub a) (fun _ m ↦ sub_ne_zero.mpr (h.ne _ (w m)))
  · exact (J.mul (U.fun_sub a)).div I y
  · exact fun _ m ↦ (h.estimate l (w m) (j _ m)).1
  · exact fun _ m ↦ (h.estimate l (w m) (j _ m)).2.1
  · exact fun _ m ↦ (h.estimate l (w m) (j _ m)).2.2
  · rwa [F,G,speed_initial (h.ne _ L) V]
  rwa [F,G,size_eq,← critical_eq,lt_div_iff₀ (dist_pos.mpr (h.ne _ L))]

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
