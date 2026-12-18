module

public import MandelbrotArea.SurgeryPressureCompare
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# An estimate for the sum of positive radial pressure and the nearest multiplicity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Pressure

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

open TwoScale (toll)


namespace Test
variable (U₀ : Test c n H R T t x)
include U₀

public lemma log_lb : 2 ≤ Real.log (t*jac H) := by
  have a := log_lower (show 0 ≤ (9:ℝ) by norm_num)
  norm_num at a
  have b := Real.log_le_log (by norm_num) (large U₀.scale)
  rw [Real.log_pow] at b
  norm_num at b
  linarith only [a,b]

public theorem signed (q : ‖Crowd.outside c n (complete n H) R (central H).val‖ ≤
    Real.exp B * ‖Crowd.outside c n (complete n H) R x‖) :
    strength c n H R t + (times n H-4)*Real.log (t*jac H) ≤
      Strip.weight c n R*(t/dist c (central H).val) + B := by
  have p := jac_pos H
  have j := U₀.positive
  have w := Real.log_le_log (by positivity) (U₀.compare q)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (Real.exp_pos _).ne'
    (by positivity),Real.log_exp,Real.log_exp,Real.log_pow,Real.log_pow] at w
  norm_num at w
  rw [times]
  linarith only [w]

public theorem log_estimate (q : ‖Crowd.outside c n (complete n H) R (central H).val‖ ≤
    Real.exp B * ‖Crowd.outside c n (complete n H) R x‖) :
    (strength c n H R t + times n H) * dist c (central H).val ≤
      Strip.weight c n R*t + B * dist c (central H).val := by
  have y : 0 ≤ times n H - 4 := by linarith only [U₀.path.old]
  have w : strength c n H R t + times n H ≤
      Strip.weight c n R*(t/dist c (central H).val) + B := by
    linarith only [U₀.signed q,mul_le_mul_of_nonneg_left U₀.log_lb y,U₀.path.old]
  have v := mul_le_mul_of_nonneg_right w U₀.distance.le
  rw [add_mul _ B,mul_assoc,div_mul_cancel₀ _ U₀.distance.ne'] at v
  exact v

end Test

end Pressure

end
end MandelbrotArea.Periods.Surgery
