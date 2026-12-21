module

public import MandelbrotArea.RadialSumAccessCycle
public import MandelbrotArea.PhysicalGrowth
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
# A logarithmic grid of potential levels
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

/-- Increment of logarithmic time. Every 256 steps halve the time. -/
@[expose] public def ratio : ℝ := Real.exp (-Real.log 2/256)

public lemma ratio_pos : 0 < ratio := Real.exp_pos _

public lemma ratio_half : ratio ^ (256:ℕ) = (2:ℝ)⁻¹ := by
  unfold ratio
  rw [← Real.exp_nat_mul,show ((256:ℕ):ℝ)*(-Real.log 2/256) = -Real.log 2 by norm_num; ring,
    Real.exp_neg,Real.exp_log (by norm_num)]

public lemma ratio_lower : 1 - 1/256 ≤ ratio := by
  have d := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  unfold ratio
  linarith only [d,Real.add_one_le_exp (-Real.log 2/256)]

public lemma ratio_upper : ratio ≤ 1 - 1/512 := by
  have d := one_add_mul_le_pow
    (show -2 ≤ ratio-1 by linarith [ratio_pos]) 256
  rw [show 1+(ratio-1)=ratio by ring,ratio_half] at d
  norm_num at d
  linarith only [d]

public lemma ratio_small : ratio < 1 := by linarith [ratio_upper]

public lemma time_limit : Tendsto (fun n : ℕ ↦ ratio^n) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_small,
    Eventually.of_forall fun i ↦ pow_pos ratio_pos i⟩

public lemma expand_time (m n : ℕ) :
    2^m * ratio^(n + 256*m) = ratio^n := by
  rw [pow_add,pow_mul,ratio_half,inv_pow,← div_eq_mul_inv,
    mul_div_cancel₀ _ (by positivity)]

end Packing

end
end MandelbrotArea.Periods.Renorm
