module

public import MandelbrotArea.RadialSumQuadraticNoAtom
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
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

/-!
# Control of the parent multiplier up to the attaching radius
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

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

public lemma transition_bound (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    (1-‖z‖)*‖transition v R z‖ ≤ 2*‖1-z‖ := by
  have b := schur_bound h e
  have a : 1-‖z‖ ≤ ‖1-z*schur v R z‖ := by
    have k := norm_sub_norm_le (1:ℂ) (z*schur v R z)
    rw [norm_one,norm_mul] at k
    linarith only [k,mul_le_of_le_one_right (norm_nonneg z) b]
  have w : ‖1-schur v R z‖ ≤ 2 := by
    have l := norm_sub_le (1:ℂ) (schur v R z)
    rw [norm_one] at l
    linarith only [b,l]
  refine (mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans ?_
  rw [transition_formula h e,norm_div,mul_div_cancel₀ _ (norm_pos_iff.mpr
    (schur_denom h e)).ne',norm_mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left w (norm_nonneg _)

public lemma transition_displacement (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    2*‖R z-v.val‖ = ratio v*‖transition v R z‖*‖R z+v.val‖ := by
  have p := ratio_positive v
  have q := norm_pos_iff.mpr (transition_ne h e).2
  rw [transition,norm_div,norm_mul,norm_mul,Complex.norm_two,Complex.norm_real,
    Real.norm_of_nonneg p.le]
  field_simp

public theorem transition_room (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) (l : ratio v*‖transition v R z‖ ≤ 1) :
    ‖R z-v.val‖ ≤ 2*(ratio v*‖transition v R z‖) := by
  have a := norm_le_norm_sub_add (R z) v.val
  have b := norm_add_le (R z) v.val
  rw [unit_norm] at a b
  have d := mul_le_mul_of_nonneg_left (show ‖R z+v.val‖ ≤ ‖R z-v.val‖+2 by
    linarith only [a,b]) (mul_nonneg (ratio_positive v).le (norm_nonneg (transition v R z)))
  linarith only [transition_displacement h e,d,mul_le_mul_of_nonneg_right l
    (norm_nonneg (R z-v.val))]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
