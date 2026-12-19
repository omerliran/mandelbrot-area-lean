module

public import MandelbrotArea.QuadHighCost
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
# Paying the cutoff at a shorter time by an arbitrary-order moment
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
open Punctures Prefix Flight.Jet
namespace High
variable {α η ρ : ℝ}
public theorem prefix_budget (g : Chain c i b') (h : Tube c n ‖critical n c‖ D B) (l : i < n)
    (s : Contacts.Deep c n 40) (k : energy c n (N+1) ≤ 1) :
    Budget c (mass b' i) (adjusted c i ‖critical n c‖ b') (rateCap N*stretch c n i) := by
  let r := ‖critical n c‖
  have a := h.pos
  have j := norm_pos_iff.mpr (h.regular l.le)
  have w := s i l
  have u : r ≤ ‖critical i c‖ := by unfold r; linarith only [a,w]
  have v : r^2*‖dyn c i‖ ≤ ‖critical i c‖ := by
    have y := koebe_quarter' ((iterate_entire c i).mono (subset_univ (ball c D)))
      ((h.land.injective l.le).mono (ball_subset_ball (by linarith only [h.land.radius])))
    rw [← critical_eq,(state _ _ _).2.deriv] at y
    change ball (critical i c) (D*‖dyn c i‖/4) ⊆ _ at y
    by_contra! m
    obtain ⟨z,t,q⟩ := y (show (0:ℂ) ∈ _ from mem_ball.mpr (by
      rw [dist_zero_left]
      unfold r at m
      linarith only [m,mul_le_mul_of_nonneg_right h.room j.le,sq_nonneg ‖critical n c‖,
        mul_nonneg (sq_nonneg ‖critical n c‖) j.le]))
    have x := h.land.prior l (ball_subset_closedBall t)
    rw [q,norm_zero] at x
    linarith only [x,h.land.width]
  have e := (single l c (N+1)).trans k
  rw [atom,dyn_succ,norm_mul,norm_mul,Complex.norm_two] at e
  exact ⟨h.adjusted_integrable_to l.le b' _,Cutoff.residual c i r,
    h.residual_integrable_to l.le (regular_point g.regular le_rfl) _,h.equation_to l.le g,
    (allowance h l.le u v 4).trans (ratio_bound a w j e)⟩

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
