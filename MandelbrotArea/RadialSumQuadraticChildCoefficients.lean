module

public import MandelbrotArea.RadialSumQuadraticPredicted
public import MandelbrotArea.RadialSumQuadraticCaratheodory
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
# Coefficient estimates up to a constant times the squared order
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

public theorem discrepancy (h : Contact U V v.val (orderOf v.val) R)
    (g : BoundedCollar U δ M) (l : 0 < j) (d : 16*(j:ℝ)*ratio v ≤ δ) :
    ‖coeff (extended V) j - predicted U v R j‖ ≤ 160*M*j*ratio v^2 := by
  have q : 0 < (j:ℝ) := by positivity
  obtain ⟨a,p,b⟩ := inner_radius l
  have e : 8/(1-(1-1/(2*(j:ℝ))))*ratio v ≤ δ := by
    rw [sub_sub_cancel,div_div_eq_mul_div,div_one]
    linarith only [d]
  have k := chartError_coeff h g a p e j
  rw [sub_sub_cancel,div_div_eq_mul_div,div_one,chartError_exact h l] at k
  linarith only [k,mul_le_mul_of_nonneg_left b
    (norm_nonneg (coeff (extended V) j - predicted U v R j))]

public lemma predicted_cap (h : Contact U V v.val (orderOf v.val) R)
    (g : BoundedCollar U δ M) (l : 0 < j) :
    ‖predicted U v R j‖ ≤ 4*M*ratio v := by
  have p := ratio_positive v
  have m := g.positive
  rw [predicted,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  refine le_trans (b:=ratio v*M*4) ?_ (by ring_nf; exact le_rfl)
  gcongr
  · exact g.speed v
  exact transition_coeff h l

public theorem child_coeff (h : Contact U V v.val (orderOf v.val) R)
    (g : BoundedCollar U δ M) (l : 0 < j) (d : 16*(j:ℝ)*ratio v ≤ δ) :
    ‖coeff (extended V) j‖ ≤ 14*M*ratio v := by
  have e := mul_le_mul_of_nonneg_right (d.trans g.le)
    (mul_nonneg g.positive.le (ratio_positive v).le)
  linarith only [e,discrepancy h g l d,predicted_cap h g l,
    norm_le_norm_sub_add (coeff (extended V) j) (predicted U v R j)]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
