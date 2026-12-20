module

public import MandelbrotArea.RadialSumQuadraticCayley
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
# Exact recovery of the parent multiplier from the normalized function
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

public lemma schur_denom (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) : 1-z*schur v R z ≠ 0 :=
  sub_ne_zero.mpr (fun g ↦ (schur_product h e).ne (by rw [← g,norm_one]))

public theorem transition_formula (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    transition v R z = (1-z)*(1-schur v R z)/(1-z*schur v R z) := by
  have P := transition_inverse h e
  have a := shift_ne (remainder_open h e)
  have b : 1-z ≠ 0 := sub_ne_zero.mpr
    (fun m ↦ (mem_ball_zero_iff.mp e).ne (by rw [← m,norm_one]))
  apply (eq_div_iff (schur_denom h e)).mpr
  unfold schur
  field_simp
  field_simp at P
  linear_combination P

/-- Recovery of the whole normalized parent multiplier inside
the child from the single mean-one function. -/
public theorem profile_transition (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    2*z*transition v R z = 1-z^2-(1-z)^2*profile v R z := by
  have q := schur_denom h e
  rw [profile,transition_formula h e]
  field_simp
  ring

public theorem transition_center (h : Contact U V v.val (orderOf v.val) R) :
    transition v R 0 = 1-schur v R 0 := by
  simp [transition_formula h (mem_ball_self one_pos)]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
