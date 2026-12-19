module

public import MandelbrotArea.RadialSumCandidateFourPolynomial
public import MandelbrotArea.RadialSumCandidateFourSeparation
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
# A strict upper bound on the area of all period-four components
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

public theorem cover : layer 4 ⊆ ⋃ i, box i := by
  intro c hc
  obtain ⟨z,hz,e⟩ := equation hc
  choose f a b using fun i ↦ Probe.contains (valid i) hz
  have h : Injective f := by
    intro i j h
    exact exclusive (c := f i) (a i) (h.symm ▸ a j)
  obtain ⟨i,rfl⟩ := exhaust h b e
  exact mem_iUnion.mpr ⟨i,a i⟩

public lemma box_area (i : Fin 6) : volume.real (box i) = (item i).R^2 * π := by
  have t := valid i
  have r : 0 ≤ (item i).R := by linarith [t.width,t.radius]
  rw [measureReal_def,box,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal r,ENNReal.coe_toReal,NNReal.coe_real_pi]

public theorem area : volume.real (layer 4) ≤ 0.0077039748*π := by
  have r : IsCompact (⋃ i, box i) := isCompact_iUnion (fun _ ↦ isCompact_closedBall _ _)
  refine (measureReal_mono cover r.measure_lt_top.ne).trans
    ((measureReal_iUnion_fintype_le box).trans_eq ?_)
  rw [Fin.sum_univ_six]
  simp only [box_area]
  norm_num [item,p0,p1,p2,p3,Probe.reflect]
  ring

public theorem strict : volume.real (layer 4) < π/128 - π/10000 := by
  linarith [area,Real.pi_pos]

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
