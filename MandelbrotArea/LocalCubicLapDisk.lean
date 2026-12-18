module

public import MandelbrotArea.LocalCubicLapPeriod
public import MandelbrotArea.SurgeryFlowRadius
public import MandelbrotArea.ReturnOffset
public import MandelbrotArea.ReverseGrowth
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
import Ray.Schwarz.Mobius

/-!
# The pseudohyperbolic disk tangent to the critical point
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

open scoped ComplexConjugate

private lemma square_gap (a : w ∈ disk) (b : z ∈ disk)
    (h : ‖mobius w z‖ < ‖w‖) :
    ‖w-z‖^2 < ‖w‖^2 * ‖1-conj w*z‖^2 := by
  rw [mobius_def,norm_div,div_lt_iff₀ (norm_mobius_denom_pos
    (mem_ball_zero_iff.mp a) (mem_ball_zero_iff.mp b))] at h
  rw [← mul_pow]
  exact pow_lt_pow_left₀ h (norm_nonneg _) (by decide)

/-- The pseudohyperbolic disk centered at w with zero on its
boundary cannot contain opposite points. -/
public theorem no_pair (a : w ∈ disk) (b : z ∈ disk)
    (h : ‖mobius w z‖ < ‖w‖) (v : ‖mobius w (-z)‖ < ‖w‖) : False := by
  have d := square_gap a b h
  have e := square_gap a (mem_ball_zero_iff.mpr
    (by rw [norm_neg]; exact mem_ball_zero_iff.mp b)) v
  rw [sub_neg_eq_add,mul_neg,sub_neg_eq_add] at e
  have i := parallelogram_law_with_norm ℝ w z
  have j := parallelogram_law_with_norm ℝ (1:ℂ) (conj w * z)
  rw [norm_one,norm_mul,RCLike.norm_conj] at j
  have k := mul_le_of_le_one_left (sq_nonneg ‖z‖)
    (pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp a).le (n:=4))
  linarith only [d,e,i,congrArg (fun t : ℝ ↦ ‖w‖^2*t) j,k]

/-- In the squared coordinate, zero is an interior point. -/
@[expose] public def window (w : ℂ) :=
  {z ∈ disk | ‖mobius (w^2) z‖ < ‖w‖}

public lemma step (a : w ∈ disk) (u : AnalyticOnNhd ℂ f disk) (t : MapsTo f disk disk)
    (v : f (w^2) = w) (b : z ∈ window w) : ‖mobius w (f z)‖ < ‖w‖ := by
  have y := Surgery.Flow.pick u t (mem_ball_zero_iff.mp (disk_square a)) (mem_ball_zero_iff.mp b.1)
  rw [v] at y
  exact y.trans_lt b.2

public lemma square_inj (a : w ∈ disk) (u : AnalyticOnNhd ℂ f disk)
    (t : MapsTo f disk disk) (v : f (w^2) = w) (d : InjOn f disk) :
    InjOn (fun z ↦ f z ^ 2) (window w) := by
  intro x hx y hy e
  rcases eq_or_eq_neg_of_sq_eq_sq (f x) (f y) e with l|l
  · exact d hx.1 hy.1 l
  have j := step a u t v hx
  rw [l] at j
  exact (no_pair a (t hy.1) (step a u t v hy) j).elim

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
