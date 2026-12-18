module

public import MandelbrotArea.RimReturnGapFlatArithmetic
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
# Decay at the inner point from a quadratic bound at the origin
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

public theorem small (p : 0 < δ) (b : 0 < B) (t : 0 < T)
    (e : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {F G : ℂ → ℂ},
      AnalyticOnNhd ℂ F (ball 0 (1+2*δ)) → AnalyticOnNhd ℂ G (ball 0 (1+2*δ)) →
      (∀ z ∈ ball (0:ℂ) (1+2*δ), 1 < B*‖F z‖) →
      (∀ z ∈ ball (0:ℂ) (1+2*δ), G z ≠ 0) →
      (∀ z ∈ ball (0:ℂ) (1+2*δ), ‖G z‖ ≤ T*Real.log (B*‖F z‖)) →
      ‖G 0‖^2*‖F 0‖ ≤ A → M < ‖F 0‖ → ‖G 1‖ < ε := by
  let K := 1+2/δ
  let C := T*(1+2*((1+δ)/δ))+1
  let Q := 2*Real.log (B*A)+4*(K-1)*Real.log (C*(4*K))-4*K*Real.log ε
  have q : 1 < K := by unfold K; linarith only [show 0 < 2/δ by positivity]
  have c₀ : 0 < C := by unfold C; positivity
  refine ⟨Real.exp Q/B,by positivity,?_⟩
  intro F G f g w nz d y x
  let h := Real.log (B*‖F 0‖)
  have v : (0:ℂ) ∈ ball (0:ℂ) (1+2*δ) := mem_ball_self (by positivity)
  have l : 0 < h := Real.log_pos (w _ v)
  have z : Q < h := by
    rw [← Real.log_exp Q]
    exact (Real.log_lt_log_iff (Real.exp_pos Q) (one_pos.trans (w _ v))).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ b).mp x)
  have V : ball (0:ℂ) (1+δ) ⊆ ball 0 (1+2*δ) := ball_subset_ball (by linarith)
  have J (z : ℂ) (m : z ∈ ball (0:ℂ) (1+δ)) : ‖G z‖ < C*h := by
    have y : dist 0 z ≤ (1+δ)/δ * (1+2*δ-dist 0 z) := by
      have M : dist 0 z < 1+δ := by rw [dist_comm];exact mem_ball.mp m
      exact M.le.trans ((div_mul_cancel₀ (1+δ) p.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (by linarith only [M]) (by positivity)))
    have H := logarithm b (by positivity) (V m) y f w
    unfold C h
    linarith only [d z (V m),mul_le_mul_of_nonneg_left H t.le,
      Real.log_pos (w _ v)]
  have O : (1:ℂ) ∈ ball (0:ℂ) (1+δ) := by
    rw [mem_ball_zero_iff,norm_one];linarith
  have r := Ramified.lower_norm (g.mono V) (fun _ m ↦ nz _ (V m)) J O
  rw [dist_zero_left,norm_one,show 1+δ-1=δ by ring, mul_one] at r
  have a := norm_pos_iff.mpr (nz _ v)
  have r₀ : 0 < ‖F 0‖ := pos_of_mul_pos_right (one_pos.trans (w _ v)) b.le
  have Y : h + 2*Real.log ‖G 0‖ ≤ Real.log (B*A) := by
    have E := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left y b.le)
    rw [Real.log_mul b.ne' (by positivity), Real.log_mul (by positivity) r₀.ne',
      Real.log_pow] at E
    unfold h
    rw [Real.log_mul b.ne' r₀.ne']
    norm_num at E
    linarith only [E]
  by_contra! N
  apply z.not_ge
  apply ceiling q c₀ l Y
  exact r.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.log_le_log e N) _) (zero_le_one.trans q.le))

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
