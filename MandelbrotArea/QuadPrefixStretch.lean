module

public import MandelbrotArea.QuadPrefixAllowance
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
import Mathlib.Analysis.Complex.ExponentialBounds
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
# Paying the error at an earlier time with a single log ratio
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
namespace Prefix
open Punctures
@[expose] public def stretch (c : ℂ) (n i : ℕ) :=
  Real.log (‖critical i c‖/‖critical n c‖)

public lemma one_term (l : i < n) (k : Weight.energy c n ≤ 1) :
    Weight.term c n i ≤ 1 := by
  refine le_trans ?_ k
  exact Finset.single_le_sum (f:=Weight.term c n)
    (fun j _ ↦ by unfold Weight.term; positivity) (Finset.mem_range.mpr l)

public lemma ratio_bound (a : 0 < r) (w : 40*r ≤ t) (p : 0 < d)
    (v : (r/t)^2/(2*t*d) ≤ 1) :
    48*π + 4*π*Real.log (4*t/r) + 2*π*Real.log (20*t/(r^2*d)) ≤ 66*π*Real.log (t/r) := by
  have b : 0 < t := by linarith
  have y : 40 ≤ t/r := (le_div_iff₀ a).mpr w
  have e : 1 ≤ Real.log (t/r) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith only [y,Real.exp_one_lt_three])
  have j : 4*t/r ≤ (t/r)^2 := by
    rw [mul_div_assoc,pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have l := Real.log_le_log (by positivity) j
  rw [Real.log_pow,Nat.cast_ofNat] at l
  have x : 20*t/(r^2*d) ≤ 40*(t/r)^4 := by
    field_simp at v ⊢
    linarith only [v]
  have g := Real.log_le_log (by positivity)
    (x.trans (show 40*(t/r)^4 ≤ (t/r)^5 by
      rw [show (t/r)^5 = (t/r)*(t/r)^4 by ring]
      exact mul_le_mul_of_nonneg_right y (by positivity)))
  rw [Real.log_pow,Nat.cast_ofNat] at g
  linarith only [mul_le_mul_of_nonneg_left e Real.pi_pos.le,
    mul_le_mul_of_nonneg_left l Real.pi_pos.le,
    mul_le_mul_of_nonneg_left g Real.pi_pos.le]

public theorem budget (g : Chain c i b') (h : Tube c n ‖critical n c‖ D B) (l : i < n)
    (s : Contacts.Deep c n 40) (k : Weight.energy c n ≤ 1) :
    Budget c (mass b' i) (adjusted c i ‖critical n c‖ b') (66*π*stretch c n i) := by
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
  have e := one_term l k
  rw [Weight.term,dyn_succ,norm_mul,norm_mul,Complex.norm_two] at e
  exact ⟨h.adjusted_integrable_to l.le b' _,Cutoff.residual c i r,
    h.residual_integrable_to l.le (regular_point g.regular le_rfl) _,h.equation_to l.le g,
    (allowance h l.le u v 4).trans (ratio_bound a w j e)⟩

end Prefix

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
