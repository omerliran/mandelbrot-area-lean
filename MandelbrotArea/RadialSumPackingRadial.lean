module

public import MandelbrotArea.RadialSumPackingTelescope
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
# A multiplier radius bound without an assumed ray portrait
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

namespace State

variable (A : State m h W c p)
include A

public lemma exp_limit :
    Tendsto (fun n ↦ Complex.exp (total c p m h W n)) atTop (𝓝 (mulAt c p m ^ h)) := by
  have d := tendsto_finsetProd (f:=fun j n ↦ secant c (X c m W (n+1) 0 j) p m)
    (a:=fun _ ↦ mulAt c p m) (Finset.range h) (fun j _ ↦ A.secant_limit 0 j)
  simp only [Finset.prod_const,Finset.card_range] at d
  exact d.congr' (Eventually.of_forall fun n ↦ (A.product n).symm)

public lemma real_limit :
    Tendsto (fun n ↦ (total c p m h W n).re) atTop
      (𝓝 (h*Real.log ‖mulAt c p m‖)) := by
  have t := A.exp_limit.norm.log (show ‖mulAt c p m ^ h‖ ≠ 0 by
    rw [norm_pow]
    exact pow_ne_zero _ A.scale_pos.ne')
  simp only [Complex.norm_exp,Real.log_exp,norm_pow,Real.log_pow] at t
  exact t

/-- The angle period bounds the radial part of the logarithmic multiplier. -/
public theorem radial :
    h*Real.log ‖mulAt c p m‖ ≤ width m * rate := by
  have l := A.average_total.limit (A.real_limit.pow 2) (Eventually.of_forall fun n ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have q : 0 < (h:ℝ) := by exact_mod_cast A.pos
  apply le_of_mul_le_mul_right _ (mul_pos q (Real.log_pos A.repelling))
  linarith only [l]

public lemma angle_test :
    min 1 (‖mulAt c p m ^ h - 1‖/2) ^ 2 ≤
      (width m:ℝ)*h*(rate*Real.log ‖mulAt c p m‖) := by
  have t := ((tendsto_const_nhds (x:=(1:ℝ))).min ((A.exp_limit.sub_const 1).norm.div_const 2)).pow 2
  apply A.average_total.limit t
  filter_upwards with n
  apply pow_le_pow_left₀ (by positivity)
  rcases le_total ‖total c p m h W n‖ 1 with k|k
  · exact min_le_of_right_le ((div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr
      (Complex.norm_exp_sub_one_le k))
  exact min_le_of_left_le k

end State

end Packing

end
end MandelbrotArea.Periods.Renorm
