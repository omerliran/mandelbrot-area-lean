module

public import MandelbrotArea.RadialSumQuadraticFixedParent
public import MandelbrotArea.RadialSumQuadraticClosedGap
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
# A normalized holomorphic function for the contact correction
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

/-- Cayley transform of the contact remainder. -/
@[expose] public def schur (v : Turn) (R : ℂ → ℂ) (z : ℂ) : ℂ :=
  (remainder v R z-1)/(remainder v R z+1)

/-- Normalizing at the origin without changing the endpoint. -/
@[expose] public def profile (v : Turn) (R : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1+z*schur v R z)/(1-z*schur v R z)

public lemma shift_ne (l : 0 ≤ z.re) : z+1 ≠ 0 := by
  apply ne_of_apply_ne Complex.re
  rw [Complex.add_re,Complex.one_re,Complex.zero_re]
  linarith only [l]

public lemma schur_bound (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) : ‖schur v R z‖ ≤ 1 := by
  rw [schur,norm_div,div_le_one (norm_pos_iff.mpr (shift_ne (remainder_open h e)))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub,Complex.normSq_add,map_one (conj : ℂ →+* ℂ),mul_one]
  linarith only [remainder_open h e]

public lemma schur_product (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) : ‖z*schur v R z‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (schur_bound h e)).trans_lt
    (mem_ball_zero_iff.mp e)

public lemma schur_analytic (h : Contact U V v.val (orderOf v.val) R) :
    AnalyticOnNhd ℂ (schur v R) (ball 0 1) := by
  intro z e
  have a := (remainder_regular h).2 z e
  exact (a.sub analyticAt_const).div (a.add analyticAt_const) (shift_ne (remainder_open h e))

public lemma profile_pos (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) : 0 < (profile v R z).re := by
  have b := schur_product h e
  have l : 1-z*schur v R z ≠ 0 := sub_ne_zero.mpr
    (fun g ↦ b.ne (by rw [← g,norm_one]))
  rw [profile,half_real,norm_one,one_pow]
  exact div_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) b (by decide : 2 ≠ 0)))
    (sq_pos_of_pos (norm_pos_iff.mpr l))

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
