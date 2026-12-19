module

public import MandelbrotArea.RadialSumCandidateTableSix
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
# The fourth-period deficit exceeds either proposed total deficit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four.Table

open MandelbrotArea.Periods.RadialSum.Candidate.Grid
open Ops

variable {α : Type} [Ops α] {E : α → ℂ} {xs ys : List α} {p q : G}

public lemma scale_pos : 0 < scaleD := by decide

public theorem cover : layer 4 ⊆ ⋃ i, (entry i).box scaleD := by
  intro c m
  obtain ⟨z,h,e⟩ := equation m
  choose f a b using fun i ↦ Tube.root (checks i) scale_pos h
  have l : Injective f := by
    intro i j d
    by_contra q
    exact Tube.exclusive scale_pos (apart i j q) (a i) (d.symm ▸ a j)
  obtain ⟨i,rfl⟩ := exhaust l b e
  exact mem_iUnion.mpr ⟨i,a i⟩

public lemma area_box (i : Fin 6) :
    volume.real ((entry i).box scaleD) = (((entry i).bound:ℝ)/scaleD)^2 * π := by
  rw [measureReal_def,Tube.box,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity),ENNReal.coe_toReal,NNReal.coe_real_pi]

public theorem upper : volume.real (layer 4) ≤ 0.0074506053600738*π := by
  have r : IsCompact (⋃ i, (entry i).box scaleD) :=
    isCompact_iUnion (fun _ ↦ isCompact_closedBall _ _)
  refine (measureReal_mono cover r.measure_lt_top.ne).trans
    ((measureReal_iUnion_fintype_le (fun i ↦ (entry i).box scaleD)).trans_eq ?_)
  rw [Fin.sum_univ_six]
  simp only [area_box]
  norm_num [entry,chart0,chart1,chart2,chart3,chart4,chart5,scaleD]
  ring

public theorem fourth_deficit : Affine.balance 4 < -0.00113692554216567 := by
  rw [balance]
  linarith only [upper,Real.pi_gt_d20]

public theorem below_shift : Affine.balance 4 < Candidate.target := by
  linarith only [fourth_deficit,Candidate.target_bounds.1]

public theorem below_odd : Affine.balance 4 < Candidate.Parity.oddTarget := by
  linarith only [fourth_deficit,Candidate.Parity.odd_target_bounds.1]

end Candidate.Four.Table

end
end MandelbrotArea.Periods.RadialSum
