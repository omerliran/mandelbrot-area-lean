module

public import MandelbrotArea.RadialSumEnergy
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
/-!
# Exact single-mode contributions to the nonlinear correction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

public abbrev Mode := ℕ × ℕ

@[expose] public def diag (t : Mode) : ℝ :=
  if t.1 = t.2 then 1/(t.1+1:ℝ) else 0

@[expose] public def diagonal (U : ↑components) (t : Mode) :=
  diag t * product U t.1 t.2

public lemma diagonal_entry (U : ↑components) (i j : ℕ) :
    diagonal U (i,j) = if i = j then centerTerm (central U) (i+1) else 0 := by
  by_cases h : i = j
  · subst j
    simp only [diagonal,diag,product,ite_true,modes_term,Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    ring
  simp [diagonal,diag,h]

public theorem diagonal_energy (U : ↑components) :
    HasSum (diagonal U) (volume.real U.val) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Collar.area_sum U)
  rw [Finset.sum_range_one,show centerTerm (central U) 0 = 0 by simp [centerTerm],sub_zero] at h
  let d : ℕ → Mode := fun i ↦ (i,i)
  apply (show Injective d from fun _ _ e ↦ congrArg Prod.fst e).hasSum_iff ?_ |>.mp
  · exact h.congr_fun fun i ↦ by simp [d,diagonal_entry]
  · rintro ⟨i,j⟩ t
    rw [diagonal_entry]
    exact ite_eq_right fun e ↦ t ⟨i,Prod.ext rfl e⟩

@[expose] public def boundary (U : ↑components) (z : ℂ) (t : Mode) : ℝ :=
  π * ((modes U t.1 * z^t.1)*conj (modes U t.2 * z^t.2)).re

public theorem boundary_energy (U : ↑components) (h : ‖z‖ = 1) :
    HasSum (boundary U z) (linearArea U z) := by
  have a := modes_expand U h
  have b := Complex.hasSum_conj'.mpr a
  have e := Complex.hasSum_re (a.mul b
    (summable_mul_of_summable_norm a.summable.norm b.summable.norm))
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at e
  exact e.mul_left _

@[expose] public def defect (U : ↑components) (z : ℂ) (t : Mode) :=
  diagonal U t - boundary U z t

public theorem defect_sum (U : ↑components) (h : ‖z‖ = 1) :
    HasSum (defect U z) (nonlinear U z) := by
  rw [nonlinear_eq]
  exact (diagonal_energy U).sub (boundary_energy U h)

public lemma defect_zero (U : ↑components) (z : ℂ) : defect U z (0,0) = 0 := by
  simp [defect,diagonal,diag,product,boundary]

public lemma defect_one (U : ↑components) (t : Mode) :
    defect U 1 t = (diag t - 1) * product U t.1 t.2 := by
  simp [defect,diagonal,product,boundary,sub_mul]

public theorem transmitted (U : ↑components) (t : Mode) :
    HasSum (fun w : Turn ↦ weight w * defect U w.val t)
      ((factor*diag t - gram t.1 t.2) * product U t.1 t.2) := by
  have b := (cell_sum (modes U) t.1 t.2).mul_left π
  have h := (weights.mul_right (diagonal U t)).sub b
  have c : factor * diagonal U t - π * cell (modes U) t.1 t.2 =
      (factor*diag t - gram t.1 t.2) * product U t.1 t.2 := by
    rw [diagonal,cell,product]
    ring
  rw [c] at h
  refine h.congr_fun fun w ↦ ?_
  rw [defect,boundary,sampleCell]
  ring

end Affine

end
end MandelbrotArea.Periods.RadialSum
