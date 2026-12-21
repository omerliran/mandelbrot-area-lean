module

public import MandelbrotArea.RadialSumPackingMultiplier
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
# A relative displacement bound on the full child disk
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

public lemma lift_distance (a : ‖w‖ = 1) (b : Complex.exp z = x)
    (c : k*‖z-Complex.log w‖^2 ≤ C*Real.log ‖x‖) (q : 0 ≤ C) :
    k*‖z-Complex.log w‖ ≤ C := by
  have d := Complex.re_le_norm (z-Complex.log w)
  rw [Complex.sub_re,Complex.log_re,a,Real.log_one,sub_zero] at d
  rw [← b,Complex.norm_exp,Real.log_exp] at c
  rcases (norm_nonneg (z-Complex.log w)).eq_or_lt with l|l
  · rw [← l,mul_zero]
    exact q
  apply le_of_mul_le_mul_right _ l
  linarith only [c,mul_le_mul_of_nonneg_left d q]

public lemma relative_exp (a : ‖w‖ = 1) (b : Complex.exp z = x)
    (p : 1 < ‖x‖) :
    ‖x-w‖ ≤ 2*‖z-Complex.log w‖*‖x‖ := by
  have d := zero_lt_one.trans p
  rcases le_total ‖z-Complex.log w‖ 1 with l|l
  · have e := Complex.norm_exp_sub_one_le l
    rw [Complex.exp_sub,b,Complex.exp_log (norm_pos_iff.mp (by rw [a]; exact one_pos)),
      div_sub_one (norm_pos_iff.mp (by rw [a]; exact one_pos)),norm_div,a,div_one] at e
    exact e.trans (le_mul_of_one_le_right (by positivity) p.le)
  have d₀ := norm_sub_le x w
  rw [a] at d₀
  linarith only [d₀,p,mul_le_mul_of_nonneg_right l d.le]

@[expose] public def cap (m : ℕ) := 2 * constant * m

public lemma cap_pos (q : 0 < m) : 0 < cap m := by
  have := constant_pos
  unfold cap
  positivity

/-- The relative displacement is bounded on the whole open child disk. -/
public theorem relative_disk (d : Child U₀ V₀ w k) (t : Contact U₀ V₀ w k F)
    (b : z ∈ ball (0:ℂ) 1) :
    k*‖F z-w‖ ≤ cap (period U₀)*‖F z‖ := by
  obtain ⟨G,_,_,_,l,y⟩ := multiplier_disk d t
  have r := lift_distance t.unit (l z b) (y z b) (by have := constant_pos; positivity)
  have j := relative_exp t.unit (l z b) (t.outside _ b)
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right r (norm_nonneg (F z))]

end Packing

end
end MandelbrotArea.Periods.Renorm
