module

public import MandelbrotArea.RimReturnGapTubeCap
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
# A relative derivative bound on connected chains avoiding zeros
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
namespace PhaseTube
open Rescaling Rescaling.Span Rescaling.Growth RootRing Preimages
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem log_bound (q : 0 < ε) (A : ℝ) (b : 0 < B) (v : Capacity K ε m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℝ} {c x : ℂ} {S : Set ℂ} {f : ℂ → ℂ},
      0 < d → (∀ z ∈ S, dist z c ≤ K*d) → c ∈ S →
      Growth.Crossing S (ε*d) c x →
      AnalyticOnNhd ℂ f univ →
      (∀ z ∈ S, ∀ y ∈ ball z (4*(ε*d)), d < B*‖f y‖^2) →
      (∀ z ∈ S, ∀ y ∈ ball z (2*(ε*d)), deriv f y ≠ 0) →
      ‖deriv f c‖^2*d ≤ A → d*‖deriv f x / f x‖ ≤ C := by
  obtain ⟨C,t,H⟩ := bounded q (show 0 < 4/ε by positivity) (B*A) v
  refine ⟨C,t,?_⟩
  intro d c x S f p o u l h w r g
  let F (y : ℂ) := (f y)^2
  let G (y : ℂ) := (d:ℂ) * (deriv f y/f y)
  have N (z) (k : z ∈ S) (y) (m : y ∈ ball z (2*(ε*d))) : f y ≠ 0 := by
    intro e
    have J := w _ k _ (ball_subset_ball (by linarith only [mul_pos q p]) m)
    rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at J
    exact p.not_ge J.le
  have J (y : ℂ) : ‖G y‖ = d*‖deriv f y / f y‖ := by
    unfold G
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  have P (z) (k : z ∈ S) (y) (m : y ∈ ball z (4*(ε*d))) :
      1 < B/d * ‖F y‖ := by
    unfold F
    rw [norm_pow,div_mul_eq_mul_div,one_lt_div p];exact w _ k _ m
  rw [← J]
  apply H (F:=F) p (div_pos b p) o u l _ _ P
  · intro z k y m
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr p.ne')
      (div_ne_zero (r _ k _ m) (N _ k _ m))
  · intro z k y m
    have U := PhaseFlat.derivative_log (mul_pos q p) (div_pos b p)
      (h.mono (subset_univ _)) (x:=y) (by
        intro a b₀
        rw [div_mul_eq_mul_div,one_lt_div p]
        exact w _ k _ (mem_ball.mpr (by
          linarith only [mem_ball.mp b₀,mem_ball.mp m,dist_triangle a y z,mul_pos q p])))
    unfold F
    rw [J,norm_div,norm_pow,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr (N _ k _ m)),
      div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ q]
    linarith only [U]
  · have e := norm_pos_iff.mpr (N _ u _ (mem_ball_self (by positivity)))
    unfold F
    rw [J,norm_div,norm_pow,show (d*(‖deriv f c‖/‖f c‖))^2*(B/d*‖f c‖^2) =
      B*(‖deriv f c‖^2*d) by field_simp]
    exact mul_le_mul_of_nonneg_left g b.le
  · exact fun _ _ ↦ (h.fun_pow 2).mono (subset_univ _)
  intro z k
  exact analyticOnNhd_const.mul ((h.deriv.mono (subset_univ _)).div
    (h.mono (subset_univ _)) (N _ k))

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
