module

public import MandelbrotArea.RadialSumQuadraticProfile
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
# Half-plane transition and an interior bound independent of the parent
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

/-- Parent multiplier in the right half-plane, scaled to have
derivative -1 at contact. -/
@[expose] public def transition (v : Turn) (R : ℂ → ℂ) (z : ℂ) : ℂ :=
  2*(R z-v.val)/((ratio v:ℂ)*(R z+v.val))

public lemma profile_cap (h : Contact U V v.val (orderOf v.val) R)
    (l : ‖z‖ ≤ r) (p : r < 1) :
    ‖profile v R z‖ ≤ (1+r)/(1-r) := by
  have e := mem_ball_zero_iff.mpr (l.trans_lt p)
  have u : ‖z*schur v R z‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (schur_bound h e)).trans l
  have g : 1-r ≤ ‖1-z*schur v R z‖ := by
    have j := norm_sub_norm_le (1:ℂ) (z*schur v R z)
    rw [norm_one] at j
    linarith only [u,j]
  rw [profile,norm_div]
  refine div_le_div₀ (by linarith only [u,norm_nonneg (z*schur v R z)]) ?_ (sub_pos.mpr p) g
  have w := norm_add_le (1:ℂ) (z*schur v R z)
  rw [norm_one] at w
  linarith only [u,w]

public lemma transition_ne (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    R z-v.val ≠ 0 ∧ R z+v.val ≠ 0 := by
  constructor
  · exact sub_ne_zero.mpr (fun a ↦ (h.outside z e).ne (by rw [a,h.unit]))
  exact fun a ↦ (h.outside z e).ne (by rw [eq_neg_of_add_eq_zero_left a,norm_neg,h.unit])

public lemma transition_inverse (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    (remainder v R z+(1+z)/(1-z))*transition v R z = 2 := by
  obtain ⟨m,n⟩ := transition_ne h e
  have t : (ratio v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ratio_positive v).ne'
  rw [remainder_formula h e,sub_add_cancel,transition]
  field_simp

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
