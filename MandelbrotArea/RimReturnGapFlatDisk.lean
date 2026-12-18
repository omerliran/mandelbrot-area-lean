module

public import MandelbrotArea.RimReturnGapFlatCurve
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
# Uniform decay of the logarithmic derivative on a moving phase disk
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

public theorem disk (p : 0 < δ) (r : 2*δ ≤ 1) (v : 0 < A) (q : 0 < d)
    (e : 0 < ε) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c a x : ℂ} {k i : ℕ} {R : ℝ} {Y : ℂ → ℂ},
      Vacant c k R A d Y → i < k →
      ‖dyn c i‖^2*dist (Y c) c ≤ K → M*dist (Y c) c < ‖critical i c‖^2 →
      (1+2*δ)*dist a c < R → dist x a ≤ d*dist (Y a) a →
      ‖speed i a (Y a) x‖ < ε := by
  obtain ⟨M,b,H⟩ := curve p v q e K
  refine ⟨M,b,?_⟩
  intro c a x k i R Y h l u z o m
  let f (w : ℂ) := w*(a-c)+c
  have A₀ : AnalyticOnNhd ℂ f (ball (0:ℂ) (1+2*δ)) :=
    fun _ _ ↦ (analyticAt_id.mul analyticAt_const).add analyticAt_const
  have J : MapsTo f (ball (0:ℂ) (1+2*δ)) (ball c R) := by
    intro w L
    rw [mem_ball,dist_eq_norm]
    unfold f
    rw [add_sub_cancel_right,norm_mul,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp L).le dist_nonneg).trans_lt o
  have X : f 1 = a := by simp [f]
  have C : a ∈ ball c R := X ▸ J
    (mem_ball_zero_iff.mpr (by rw [norm_one];linarith only [p]))
  let w := (x-a)/(Y a-a)
  have U : ‖w‖ ≤ d := by
    unfold w
    rwa [norm_div,← dist_eq_norm,← dist_eq_norm,div_le_iff₀ (dist_pos.mpr (h.ne _ C))]
  let g (s : ℂ) := f s + s*w*(Y (f s)-f s)
  have B₀ : AnalyticOnNhd ℂ g (ball (0:ℂ) (1+2*δ)) :=
    A₀.fun_add ((analyticOnNhd_id.mul analyticOnNhd_const).mul ((h.ana.comp A₀ J).fun_sub A₀))
  have V : g 1 = x := by
    unfold g w
    rw [X,one_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr (h.ne _ C))]
    ring
  have W (t) (a₁ : t ∈ ball (0:ℂ) (1+2*δ)) :
      dist (g t) (f t) ≤ 2*d*dist (Y (f t)) (f t) := by
    rw [dist_eq_norm]
    unfold g
    rw [add_sub_cancel_left,norm_mul,norm_mul,← dist_eq_norm]
    have L : ‖t‖ ≤ 2 := by linarith only [r,mem_ball_zero_iff.mp a₁]
    exact mul_le_mul_of_nonneg_right (mul_le_mul L U (norm_nonneg _) (by norm_num)) dist_nonneg
  have E := H h l u z A₀ B₀ (by simp [f]) (by simp [f,g]) J W
  rwa [X,V] at E

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
