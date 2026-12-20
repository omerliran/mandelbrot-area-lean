module

public import MandelbrotArea.RadialSumQuadraticValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Sign and coercivity estimates for the transfer coefficients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

public lemma mass_nonnegative (h : 3 ≤ p) : 0 ≤ mass p :=
  (discount_sum h).nonneg (fun w ↦ by unfold discount; positivity)

public lemma zeta_four_le : zeta 4 ≤ 10/9 := by
  have d : zeta 4 = π^4/90 := (zeta_sum (by decide : 1 < 4)).unique hasSum_zeta_four
  rw [d]
  have r : π^2 ≤ 10 := by nlinarith only [Real.pi_pos,Real.pi_lt_d2]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) r 2]

public lemma alpha_bounds : 1 ≤ alpha ∧ alpha ≤ 3 := by
  have l := sub_pos.mpr (mass_lt (by decide : 3 ≤ 4))
  have a := mass_nonnegative (by decide : 3 ≤ 4)
  have b : zeta 2 = π^2/6 := (zeta_sum (by decide : 1 < 2)).unique hasSum_zeta_two
  have r : zeta 2 ≤ 5/3 := by rw [b]; nlinarith only [Real.pi_pos,Real.pi_lt_d2]
  have y : mass 4 ≤ 2/3 := by
    rw [mass, div_le_iff₀ (zeta_pos (by decide : 1 < 4))]
    linarith only [r,zeta_one (by decide : 1 < 4),
      zeta_mono (by decide : 1 < 2) (by decide : 2 ≤ 4-1)]
  rw [alpha,le_div_iff₀ l,div_le_iff₀ l]
  constructor <;> linarith only [a,y]

public lemma beta_bounds : -(alpha/4) ≤ beta ∧ beta ≤ 0 := by
  have a := zero_lt_one.trans_le alpha_bounds.1
  have l := zeta_one (by decide : 1 < 4)
  have r := zeta_one (by decide : 1 < 6)
  have y := zeta_mono (by decide : 1 < 4) (by decide : 4 ≤ 6)
  have h : beta = alpha*(1-zeta 6*(2-1/zeta 4)) := by
    apply mul_right_cancel₀ (angle_pos (by decide : 3 ≤ 6)).ne'
    rw [beta_eq,cosine,cosine]
    field_simp
    ring
  have g : 1 ≤ 2-1/zeta 4 := by
    linarith only [one_div_le_one_div_of_le zero_lt_one l]
  have d : zeta 6*(2-1/zeta 4) ≤ 5/4 := by
    apply (mul_le_mul_of_nonneg_right y (zero_le_one.trans g)).trans
    rw [mul_sub,mul_one_div,div_self (by positivity)]
    linarith only [zeta_four_le]
  rw [h]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left d a.le]
  exact mul_nonpos_of_nonneg_of_nonpos a.le
    (sub_nonpos.mpr (one_le_mul_of_one_le_of_one_le r g))

public lemma gamma_floor : 1/2 ≤ gamma := by
  have a := zero_lt_one.trans_le alpha_bounds.1
  have b := beta_bounds.2
  have m := mass_nonnegative (by decide : 3 ≤ 4)
  have n := mass_nonnegative (by decide : 3 ≤ 6)
  have k := mass_nonnegative (by decide : 3 ≤ 8)
  rw [gamma,le_div_iff₀ (sub_pos.mpr (mass_lt (by decide : 3 ≤ 8)))]
  linarith only [k,mul_nonneg a.le (show 0 ≤ mass 4+2*mass 6+mass 8 by positivity),
    mul_nonpos_of_nonpos_of_nonneg b (add_nonneg n k)]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
