module

public import MandelbrotArea.RadialSumQuadraticDecay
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
# Closed evaluation over every finite word of attachment angles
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

public lemma finite_bound (u : Pair) (I : Finset Path) :
    ∑ l ∈ I, energy (march u l) ≤ value u := by
  let n := I.sup List.length + 1
  have e : ∑ l ∈ I, energy (march u l) = ∑ l ∈ I, cut n u l := by
    refine Finset.sum_congr rfl fun l h ↦ ?_
    exact (ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup (f:=List.length) h))).symm
  rw [e]
  have t := partial_estimate n u
  have v : ∑ l ∈ I, cut n u l ≤ ∑' l, cut n u l :=
    t.1.sum_le_tsum I (fun l _ ↦ cut_ge n u l)
  exact v.trans t.2.1

/-- The closed quadratic form sums the areas of the transported
polynomial charts, including every finite string of angles exactly once. -/
public theorem all_paths (u : Pair) :
    HasSum (fun l : Path ↦ energy (march u l)) (value u) := by
  have a : Summable (fun l : Path ↦ energy (march u l)) :=
    summable_of_sum_le (fun _ ↦ energy_ge _) (finite_bound u)
  apply a.hasSum_iff.mpr
  apply le_antisymm
  · exact le_of_tendsto a.hasSum (Eventually.of_forall (finite_bound u))
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one decay_mem.1 decay_mem.2).mul_const (value u)
  rw [zero_mul] at t
  apply sub_nonpos.mp
  apply ge_of_tendsto t
  refine Eventually.of_forall ?_
  intro n
  have e := partial_estimate n u
  exact (sub_le_sub_left (e.1.tsum_le_tsum (cut_le n u) a) _).trans e.2.2

public theorem model_area (u : Pair) :
    HasSum (fun l : Path ↦ π*energy (march u l)) (π*value u) :=
  (all_paths u).mul_left π

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
