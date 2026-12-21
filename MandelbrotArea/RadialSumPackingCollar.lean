module

public import MandelbrotArea.RadialSumPackingCap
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
# Uniform collars for the transition and its reciprocal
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

open NeutralCycle Arc
variable {U₀ V₀ : ↑components}

/-- For large order the entire multiplier image lies in a fixed
collar of the attaching point. -/
public theorem absolute_disk (d : Child U₀ V₀ w k) (t : Contact U₀ V₀ w k F)
    (b : z ∈ ball (0:ℂ) 1) (e : 2*cap (period U₀) ≤ k) :
    ‖F z‖ ≤ 2 ∧ k*‖F z-w‖ ≤ 2*cap (period U₀) := by
  have p := cap_pos (period_pos U₀)
  have l := relative_disk d t b
  have a := norm_le_norm_sub_add (F z) w
  rw [t.unit] at a
  have u : ‖F z‖ ≤ 2 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [l,mul_le_mul_of_nonneg_right e (norm_nonneg (F z-w)),
      mul_le_mul_of_nonneg_left a p.le]
  exact ⟨u,by linarith only [l,mul_le_mul_of_nonneg_left u p.le]⟩

/-- No lower cutoff on k is required in reciprocal coordinates. -/
public theorem reciprocal_disk (d : Child U₀ V₀ w k) (t : Contact U₀ V₀ w k F)
    (b : z ∈ ball (0:ℂ) 1) : k*‖1-w*(F z)⁻¹‖ ≤ cap (period U₀) := by
  have a := zero_lt_one.trans (t.outside _ b)
  have e : 1-w*(F z)⁻¹ = (F z-w)/F z := by
    rw [sub_div,div_self (norm_pos_iff.mp a),div_eq_mul_inv]
  rw [e,norm_div,← mul_div_assoc,div_le_iff₀ a]
  exact relative_disk d t b

public theorem reciprocal_floor (d : Child U₀ V₀ w k) (t : Contact U₀ V₀ w k F)
    (b : z ∈ ball (0:ℂ) 1) : k*(1-‖(F z)⁻¹‖) ≤ cap (period U₀) := by
  have a := norm_sub_norm_le (1:ℂ) (w*(F z)⁻¹)
  rw [norm_one,norm_mul,t.unit,one_mul] at a
  exact (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans (reciprocal_disk d t b)

end Packing

end
end MandelbrotArea.Periods.Renorm
