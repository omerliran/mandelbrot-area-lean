module

public import MandelbrotArea.RadialSumPackingLift
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# Two-point control of the logarithmic multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

/-- Differences of discrete logarithmic displacements converge to
the difference of the lifted multiplier logs, times the period of the angle. -/
public lemma total_difference (A : Family m f g F) (u : Rays m h W f g)
    (d : ContinuousOn G (ball 0 1)) (l : ∀ z ∈ ball (0:ℂ) 1, Complex.exp (G z) = F z)
    (a : x ∈ ball (0:ℂ) 1) (b : y ∈ ball (0:ℂ) 1) :
    Tendsto (fun n ↦ total (f x) (g x) m h W n-total (f y) (g y) m h W n)
      atTop (𝓝 (h*(G x-G y))) := by
  have e := log_differences isOpen_ball (convex_ball _ _).isPreconnected
    (remainder_cont A u d) (fun _ j ↦ joint_error A u j d l) a b
  have p := e.add_const ((h:ℂ)*(G x-G y))
  rw [zero_add] at p
  apply p.congr'
  filter_upwards with n
  unfold remainder
  ring

public lemma norm_square_difference (x y : ℂ) : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  have q := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  linarith only [q,sq_nonneg (‖x‖-‖y‖)]

/-- A two-point disk estimate for a logarithm of the old multiplier. -/
public theorem pair (A : Family m f g F) (u : Rays m h W f g)
    (d : ContinuousOn G (ball 0 1)) (l : ∀ z ∈ ball (0:ℂ) 1, Complex.exp (G z) = F z)
    (a : x ∈ ball (0:ℂ) 1) (b : y ∈ ball (0:ℂ) 1) :
    h*‖G x-G y‖^2 ≤ 2*(width m:ℝ)*rate * (Real.log ‖F x‖ + Real.log ‖F y‖) := by
  have k := ((state_at A u a).average_total.add (state_at A u b).average_total).scale
    (by norm_num : (0:ℝ) ≤ 2)
  have p := k.limit ((total_difference A u d l a b).norm.pow 2)
    (Eventually.of_forall fun _ ↦ norm_square_difference _ _)
  rw [norm_mul,Complex.norm_natCast,A.multiplier x a,A.multiplier y b] at p
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < h by exact_mod_cast u.pos)
  linarith only [p]

end Packing

end
end MandelbrotArea.Periods.Renorm
