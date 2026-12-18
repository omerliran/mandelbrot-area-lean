module

public import MandelbrotArea.QuadBandStationary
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
# Simple residue bounds in terms of ordinary orbit derivatives
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

namespace Weight
variable (g : Chain c n b) (h : DeepLanding c n r ‖critical n c‖)

include h in
public lemma distance (l : i < n) : r*‖dyn c i‖ ≤ 4*‖critical i c‖ := by
  have a := koebe_quarter' ((iterate_entire c i).mono (subset_univ (ball c r)))
    ((h.injective l.le).mono (ball_subset_ball (by linarith only [h.radius])))
  rw [← critical_eq,(state _ _ _).2.deriv] at a
  change ball (critical i c) (r*‖dyn c i‖/4) ⊆ _ at a
  by_contra! m
  obtain ⟨z,t,q⟩ := a (show (0:ℂ) ∈ _ from mem_ball.mpr (by
    rw [dist_zero_left]; linarith only [m]))
  have u := h.prior l (ball_subset_closedBall t)
  rw [q,norm_zero] at u
  linarith only [u,h.width]

include g h

public lemma curvature (l : i ≤ n) : r * ‖bend c i‖ ≤ 3 := by
  have a : AnalyticOnNhd ℂ ((quad c)^[i]) (ball c r) :=
    (iterate_entire c i).mono (subset_univ _)
  have m : MapsTo (deriv ((quad c)^[i])) (ball c r)
      (closedBall (deriv ((quad c)^[i]) c) (3*‖dyn c i‖)) := by
    intro z b
    rw [mem_closedBall,dist_eq_norm,(state _ _ _).2.deriv,(state _ _ _).2.deriv]
    change ‖mulAt c z i - dyn c i‖ ≤ _
    exact (norm_sub_le _ _).trans (by linarith only [(h.move l (ball_subset_closedBall b)).2])
  have w := Complex.norm_deriv_le_div_of_mapsTo_ball a.deriv.differentiableOn m h.radius
  rw [second (regular_deriv g.regular (Nat.succ_le_succ l)),norm_mul,le_div_iff₀ h.radius] at w
  have o := norm_pos_iff.mpr (regular_deriv g.regular (show i ≤ n+1 by omega))
  apply le_of_mul_le_mul_right _ o
  linarith only [w]

public lemma residue (l : i ≤ n) : r * ‖dyn c i‖ * ‖b i‖ ≤ 7 := by
  have s : r * ‖dyn c n / critical n c‖ = 1 := by
    rw [norm_div,← mul_div_assoc,h.size,div_self h.width.ne']
  have e : dyn c i * b i = dyn c n/critical n c + bend c n - bend c i := by
    rw [← g.first,← g.partial_sum l,add_sub_cancel_right]
  rw [mul_assoc,← norm_mul,e]
  have a := (norm_sub_le (dyn c n/critical n c+bend c n) (bend c i)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  linarith only [s,curvature g h l,curvature g h le_rfl,
    mul_le_mul_of_nonneg_left a h.radius.le]

public lemma residue_bound (l : i < n) :
    (1 + ‖b i‖*‖critical i c‖) * (r*‖dyn c i‖) ≤ 11*‖critical i c‖ := by
  linarith only [distance h l,mul_le_mul_of_nonneg_right
    (residue g h l.le) (norm_nonneg (critical i c))]

end Weight

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
