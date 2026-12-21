module

public import MandelbrotArea.RadialSumPackingAverage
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
# Average squared displacement is controlled by the multiplier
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

/-- Rate in the squared displacement estimate for one step. -/
@[expose] public def rate : ℝ := 384^2 * 16 * (2 / Real.log 2)

public lemma rate_pos : 0 < rate := by
  have l := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold rate
  positivity

public lemma growth_rate (a : 1 ≤ B) (b : 1 < t) (N K : ℕ) :
    384^2 * (16*(Real.log (B*(t^2)^(N+K))/Real.log 2+2)) =
    384^2 * (16*(Real.log (B*(t^2)^N)/Real.log 2+2)) + K*(rate*Real.log t) := by
  have u := zero_lt_one.trans_le a
  have v := zero_lt_one.trans b
  rw [Real.log_mul u.ne' (by positivity),Real.log_mul u.ne' (by positivity),
    Real.log_pow,Real.log_pow (t^2) N,Real.log_pow t 2,Nat.cast_add]
  unfold rate
  push_cast
  ring

namespace State

variable (A : State m h W c p)
include A

public lemma average_work : Average (work c p m h W) (rate*Real.log ‖mulAt c p m‖) := by
  obtain ⟨B,q,y⟩ := A.distance_floor
  obtain ⟨N,b⟩ := eventually_atTop.1 (A.bounds.and y)
  filter_upwards [eventually_ge_atTop N] with n v
  let t := ‖mulAt c p m‖
  have k : 1 < t := A.repelling
  refine ⟨384^2*(16*(Real.log (B*(t^2)^n)/Real.log 2+2)),fun K ↦ ?_⟩
  rw [← growth_rate q k]
  have g : 1 ≤ t^2 := one_le_pow₀ k.le
  apply block_energy A (b n v).1.1 (one_le_mul_of_one_le_of_one_le q (one_le_pow₀ g))
    (fun _ l ↦ (Finset.mem_Ico.mp l).1)
  intro i h e l
  obtain ⟨w,z⟩ := Finset.mem_Ico.mp h
  obtain ⟨⟨_,s⟩,d⟩ := b i (v.trans w)
  refine ⟨(s e l).1,(d e l).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g z.le)
    (zero_le_one.trans q)) dist_nonneg

public theorem average_total :
    Average (fun n ↦ ‖total c p m h W n‖^2)
      ((width m:ℝ)*h*(rate*Real.log ‖mulAt c p m‖)) :=
  (A.average_work.scale (by positivity : (0:ℝ) ≤ (width m:ℝ)*h)).mono (total_bound c p m h W)

end State

end Packing

end
end MandelbrotArea.Periods.Renorm
