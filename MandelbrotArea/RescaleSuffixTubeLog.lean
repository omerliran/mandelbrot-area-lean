module

public import MandelbrotArea.RescaleSuffixTubeSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Propagation with a single power of the orbit size
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace SuffixTube
open Ramified Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap Univalent
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public lemma log_bound (q : 0 < ε) (A : ℝ) (b : 0 < B) (v : Capacity K ε m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {r : ℝ} {c x : ℂ} {S : Set ℂ} {f : ℂ → ℂ},
      0 < r → (∀ z ∈ S, dist z c ≤ K*r^2) → c ∈ S →
      Growth.Crossing S (ε*r^2) c x →
      AnalyticOnNhd ℂ f univ →
      (∀ z ∈ S, ∀ y ∈ ball z (4*(ε*r^2)), r^2 < B*‖f y‖^2) →
      (∀ z ∈ S, ∀ y ∈ ball z (2*(ε*r^2)), deriv f y ≠ 0) →
      ‖deriv f c‖^2*r^3 ≤ A*‖f c‖ → r^2*‖deriv f x / f x‖ ≤ C := by
  obtain ⟨C,t,H⟩ := PhaseTube.bounded q (show 0 < 8/ε by positivity) (Real.sqrt B*A) v
  refine ⟨C,t,?_⟩
  intro r c x S f p o u l h w a g
  let D := Real.sqrt B/r
  have m₀ : 0 < D := by unfold D;positivity
  let G (y : ℂ) := ((r^2:ℝ):ℂ) * (deriv f y/f y)
  have P (z) (k : z ∈ S) (y) (m : y ∈ ball z (4*(ε*r^2))) :
      1 < D*‖f y‖ := by
    unfold D
    rw [div_mul_eq_mul_div,one_lt_div p]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,Real.sq_sqrt b.le]
    exact w _ k _ m
  have N (z) (k : z ∈ S) (y) (m : y ∈ ball z (2*(ε*r^2))) : f y ≠ 0 := by
    intro e
    have J := P _ k _ (ball_subset_ball (by linarith only [show 0 < ε*r^2 by positivity]) m)
    rw [e,norm_zero,mul_zero] at J
    exact one_pos.not_ge J.le
  have J (y : ℂ) : ‖G y‖ = r^2*‖deriv f y / f y‖ := by
    unfold G
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  rw [← J]
  apply H (F:=f) (sq_pos_of_pos p) m₀ o u l (fun _ _ ↦ h.mono (subset_univ _)) _ P
  · intro z k y m
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos p).ne')
      (div_ne_zero (a _ k _ m) (N _ k _ m))
  · intro z k y m
    have U := PhaseFlat.derivative_log (mul_pos q (sq_pos_of_pos p)) (sq_pos_of_pos m₀)
      (h.mono (subset_univ _)) (x:=y) (by
        intro x i
        rw [← mul_pow]
        exact one_lt_pow₀ (P _ k _ (mem_ball.mpr (by
          linarith only [mem_ball.mp i,mem_ball.mp m,dist_triangle x y z,
            show 0 < ε*r^2 by positivity]))) (by decide : (2:ℕ) ≠ 0))
    rw [← mul_pow,Real.log_pow] at U
    norm_num at U
    rw [J,norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr (N _ k _ m)),
      div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ q]
    linarith only [U]
  · have e := norm_pos_iff.mpr (N _ u _ (mem_ball_self (by positivity)))
    rw [J,norm_div,show (r^2*(‖deriv f c‖/‖f c‖))^2*(D*‖f c‖) =
      Real.sqrt B*(‖deriv f c‖^2*r^3/‖f c‖) by unfold D; field_simp]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ e).mpr g) (Real.sqrt_nonneg _)
  intro z k
  exact analyticOnNhd_const.mul ((h.deriv.mono (subset_univ _)).div
    (h.mono (subset_univ _)) (N _ k))

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
