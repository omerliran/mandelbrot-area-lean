module

public import MandelbrotArea.RadialSumWeightedSigns
public import MandelbrotArea.RadialSumCandidateTest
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
# Consequences for both proposed finite radial values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
open Candidate.Parity

public theorem odd_iff :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial ↔
    volume.real attracting = oddArea := by
  rw [oddRadial,Affine.unweighted,← Affine.finite_part,
    mul_right_inj' (by norm_num : (-2:ℂ) ≠ 0),Complex.ofReal_inj]

public theorem trial_window
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) ∈ ({Candidate.radial,oddRadial} : Set ℂ)) :
    Candidate.Fits (volume.real attracting) := by
  rcases h with l|l
  · rw [Candidate.area_iff.mp l]
    exact Candidate.fits
  · rw [odd_iff.mp l]
    exact odd_fits

public theorem necessary
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) ∈ ({Candidate.radial,oddRadial} : Set ℂ)) :
    (∑' n : ℕ, if 4 ∣ n ∧ ¬ 8 ∣ n then Affine.balance n else 0) < -0.00030318466865 ∧
    (∑' n : ℕ, if 4 ∣ n then Affine.balance n else 0) < -0.00058051253984 ∧
    ∃ t ∈ Ioo (0:ℝ) 1, change t = 0 := by
  have e := trial_window h
  rw [exact_band,all_four]
  exact ⟨second e.2,all_four_upper e,crossing (by linarith only [(Candidate.correction_bounds e).1])⟩

public theorem quotient {F : ℝ → ℝ} (k : ℕ) (g : ContinuousOn F (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, pieces k t = pieces k 0 + t*F t) :
    EqOn (pieces (k+1)) F (Icc 0 1) := by
  have e : EqOn (pieces (k+1)) F (Ioc 0 1) := by
    intro t a
    have p := h t ⟨a.1.le,a.2⟩
    rw [pieces_step a.1.le a.2 k] at p
    exact mul_left_cancel₀ a.1.ne' (add_left_cancel p)
  exact e.of_subset_closure (pieces_continuous _) g Ioc_subset_Icc_self
    (by rw [closure_Ioc zero_ne_one])

public theorem affine_lower
    (h : ∀ t ∈ Icc (0:ℝ) 1, change t = α+t*β) :
    1.50690659341465 < volume.real attracting := by
  have L : EqOn (pieces 1) (fun _ ↦ β) (Icc 0 1) := by
    refine quotient 0 continuousOn_const fun t u ↦ ?_
    rw [pieces_zero u.1 u.2,pieces_zero le_rfl zero_le_one,h t u,
      h 0 (left_mem_Icc.mpr zero_le_one),zero_mul,add_zero]
  have M : EqOn (pieces 2) (fun _ ↦ 0) (Icc 0 1) := by
    refine quotient 1 continuousOn_const fun t u ↦ ?_
    rw [L u,L (left_mem_Icc.mpr zero_le_one),mul_zero,add_zero]
  have m : pieces 2 0 = 0 := M (left_mem_Icc.mpr zero_le_one)
  have d := second_upper
  rw [m] at d
  exact sub_pos.mp (pos_of_mul_pos_right d (by linarith [odd_weight_bounds.2]))

public theorem nonlinear
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) ∈ ({Candidate.radial,oddRadial} : Set ℂ)) :
    ¬ ∃ x y : ℝ, ∀ t ∈ Icc (0:ℝ) 1, change t = x+t*y := by
  rintro ⟨x,y,u⟩
  linarith only [affine_lower u,(trial_window h).2]

end Weighted

end
end MandelbrotArea.Periods.RadialSum
