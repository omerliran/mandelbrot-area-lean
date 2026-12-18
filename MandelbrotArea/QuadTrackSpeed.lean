module

public import MandelbrotArea.QuadTrackVariation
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The cost of motion in the normalized parameter
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
public lemma inverse_rate (p : Scale c n ‖critical n c‖ A) (v : ρ < 1) (j : r ≤ ρ)
    (h : Disk (change c n) c r g U) (m : z ∈ ball (0:ℂ) r) :
    (1-ρ)*(‖Prefix.rate (g z) n‖*‖deriv g z‖) ≤ 1 := by
  have q : (change c n) ∘ g =ᶠ[𝓝 z] id :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds m) (fun _ b ↦ h.right _ b)
  have u := q.deriv_eq
  rw [deriv_comp z (analytic c n _ (mem_univ _)).differentiableAt
    (h.analytic _ m).differentiableAt,change_deriv,deriv_id] at u
  have x : 1-ρ ≤ ‖1+z‖ := by
    have w := norm_sub_norm_le 1 (-z)
    rw [norm_one,sub_neg_eq_add,norm_neg] at w
    linarith only [j,mem_ball_zero_iff.mp m,w]
  have y := norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr v) x)
  have o := state_ne p le_rfl
  have e : (1+z)*(Prefix.rate (g z) n * deriv g z) = 1 := by
    rw [Prefix.rate,factor p,h.right z m]
    field_simp at u ⊢
    exact u
  exact (mul_le_mul_of_nonneg_right x (by positivity :
    0 ≤ ‖Prefix.rate (g z) n‖*‖deriv g z‖)).trans (by rw [← norm_mul,← norm_mul,e,norm_one])

public lemma estimate (d : 0 < D) (w : 0 < η) (v : ρ < 1)
    (x : E ≤ 2*D) (y : X ≤ η*(1-ρ)/4 * E * B)
    (p : (1-ρ)*(B*C) ≤ 1) (t : 0 ≤ B) (q : 0 ≤ C) :
    X*C ≤ η/2*D := by
  have b := sub_pos.mpr v
  linarith only [mul_le_mul_of_nonneg_right y q,
    mul_le_mul_of_nonneg_right x (show 0 ≤ η*(1-ρ)*B*C by positivity),
    mul_le_mul_of_nonneg_left p (show 0 ≤ η*D by positivity)]

public lemma speed (p : Scale c n ‖critical n c‖ A)
    (q : Data c n ρ η K (η*(1-ρ)/4)) (w : 0 < η) (k : η ≤ 1/2)
    (v : ρ < 1) (j : r ≤ ρ) (h : Disk (change c n) c r g (box c n η))
    (l : i < n) (m : z ∈ ball (0:ℂ) r) :
    ‖Prefix.rate (g z) i‖*‖deriv g z‖ ≤ η/2*stretch c n i ∧
    ‖Prefix.velocity (g z) i-Prefix.velocity (g z) n‖*‖deriv g z‖ ≤ η/2*stretch c n i := by
  have t : g z ∈ frame c n ρ η :=
    ⟨by rw [h.right z m]; exact (mem_ball_zero_iff.mp m).le.trans j,h.range m⟩
  have b := q.bounds _ t
  have d : 0 < stretch c n i := by linarith only [q.depth _ l]
  have x := (relative d k l t.2).2
  have y := inverse_rate p v j h m
  exact ⟨estimate d w v x (b.earlier i l) y (norm_nonneg _) (norm_nonneg _),
    estimate d w v x (b.ratios i l) y (norm_nonneg _) (norm_nonneg _)⟩

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
