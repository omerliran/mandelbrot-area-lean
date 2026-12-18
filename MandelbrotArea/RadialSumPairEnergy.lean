module

public import MandelbrotArea.RadialSumRepresented
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Finite Lauricella formulas for complete cross energies, with all Taylor orders evaluated
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

open Lauricella

@[expose] public def pairing (x y : Space) (U : ↑components) :=
  ∑' i : ℕ, inner ℝ (x (U,i)) (y (U,i))

public theorem pairing_sum (x y : Space) :
    HasSum (pairing x y) (inner ℝ x y) :=
  (lp.hasSum_inner (𝕜:=ℝ) x y).prod_fiberwise fun U ↦
    ((lp.summable_inner (𝕜:=ℝ) x y).prod_factor U).hasSum

public theorem pairing_bound (x y : Space) :
    (∑' U, ‖pairing x y U‖) ≤ ‖x‖ * ‖y‖ := by
  let b := fun U : ↑components ↦ ∑' i, inner ℝ (lp.toNorm x (U,i)) (lp.toNorm y (U,i))
  have j := lp.hasSum_inner (𝕜:=ℝ) (lp.toNorm x) (lp.toNorm y)
  have v : HasSum b (inner ℝ (lp.toNorm x) (lp.toNorm y)) :=
    j.prod_fiberwise fun U ↦ (j.summable.prod_factor U).hasSum
  have g (U : ↑components) : ‖pairing x y U‖ ≤ b U := by
    apply HasSum.norm_le_of_bounded
      ((lp.summable_inner (𝕜:=ℝ) x y).prod_factor U).hasSum
      (j.summable.prod_factor U).hasSum
    intro i
    rw [Real.inner_apply]
    exact norm_inner_le_norm _ _
  apply (hasSum_le g (pairing_sum x y).summable.norm.hasSum v).trans
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    simpa only [lp.norm_toNorm] using
      (norm_inner_le_norm (𝕜:=ℝ) (lp.toNorm x) (lp.toNorm y)))

public theorem Represented.pair {x y : Space} (h : Represented x) (g : Represented y)
    (U : ↑components) : (pairing x y U : ℂ) ∈ constants := by
  obtain ⟨u,p,e⟩ := h U 1 Angle.one
  obtain ⟨v,q,f⟩ := g U 1 Angle.one
  have b : pairing x y U = inner ℝ u v := by
    rw [pairing,lp.inner_eq_tsum]
    exact tsum_congr fun i ↦ by rw [e,f,one_pow,one_mul,one_mul]
  rw [b]
  exact p.finite_inner q

@[expose] public def interaction (n : ℕ) (U : ↑components) :=
  pairing impulse (shift^[n] impulse) U

public theorem interaction_formula (n : ℕ) (U : ↑components) :
    ∃ E : Formula, E.eval = (interaction n U : ℂ) :=
  finite_formula (represented_impulse.pair (represented_impulse.iterate n) U)

public theorem interaction_row (n : ℕ) :
    HasSum (interaction n) (inner ℝ impulse (shift^[n] impulse)) :=
  pairing_sum _ _

public theorem interaction_bound_row (n : ℕ) :
    (∑' U, ‖interaction n U‖) ≤ ratio^n * ‖impulse‖^2 := by
  exact (pairing_bound _ _).trans_eq (by rw [iterate_size]; ring)

public theorem absolute_interactions :
    Summable (fun p : ℕ × ↑components ↦ interaction p.1 p.2) := by
  rw [← summable_norm_iff,summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  exact ⟨fun n ↦ (interaction_row n).summable.norm,
    ((summable_geometric_of_lt_one ratio_nonneg rate).mul_right (‖impulse‖^2)).of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) interaction_bound_row⟩

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
