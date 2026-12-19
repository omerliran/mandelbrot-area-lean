module

public import MandelbrotArea.RadialSumWeightedBandVerified
public import MandelbrotArea.RadialSumCandidateGridSplitEarly
public import MandelbrotArea.RadialSumCandidateGridSplitLater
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
# Certified areas in six separate dyadic layers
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
namespace Zeros
open Candidate.Grid Candidate.Grid.Blocks.Fast

public lemma measured (f : 0 < k) {r : ℕ} (g : Band.Row (Blocks.order k) r) :
    2 * mass r ≤ masses k 0 := by
  obtain ⟨S,h,u⟩ := g
  refine u.trans (lower le_rfl zero_le_one ?_)
  intro U b
  have p := period_pos U
  have F := h U b
  simp only [Blocks.order,decide_eq_true_eq] at F
  refine ⟨(one_lt_pow₀ (by decide : (1:ℕ) < 2) f.ne').trans_le (Nat.le_of_dvd p F.1),?_⟩
  simp only [padicValNat_dvd_iff_le p.ne'] at F
  rw [factor_zero,ite_eq_left (by omega)]

public theorem layer3 : 0.0052726832399 < masses 3 0 := by
  have p := measured (by decide : 0 < 3) (unite SplitEarly.layer3 SplitLater.layer3)
  rw [Candidate.Grid.mass,H] at p
  push_cast at p
  linarith only [p,Real.pi_gt_d20]

public theorem layer4 : 0.0010692167248 < masses 4 0 := by
  have p := measured (by decide : 0 < 4) (unite SplitEarly.layer4 SplitLater.layer4)
  rw [Candidate.Grid.mass,H] at p
  push_cast at p
  linarith only [p,Real.pi_gt_d20]

public theorem layer5 : 0.0002102015077 < masses 5 0 := by
  have p := measured (by decide : 0 < 5) (unite SplitEarly.layer5 SplitLater.layer5)
  rw [Candidate.Grid.mass,H] at p
  push_cast at p
  linarith only [p,Real.pi_gt_d20]

public theorem layer6 : 0.0000399918524 < masses 6 0 := by
  have p := measured (by decide : 0 < 6) (unite SplitEarly.layer6 SplitLater.layer6)
  rw [Candidate.Grid.mass,H] at p
  push_cast at p
  linarith only [p,Real.pi_gt_d20]

public theorem layer7 : 0.0000067136211 < masses 7 0 := by
  have p := measured (by decide : 0 < 7) (unite SplitEarly.layer7 SplitLater.layer7)
  rw [Candidate.Grid.mass,H] at p
  push_cast at p
  linarith only [p,Real.pi_gt_d20]

public theorem layer8 : 0.0000011940879 < masses 8 0 := by
  have p := measured (by decide : 0 < 8) (unite SplitEarly.layer8 SplitLater.layer8)
  rw [Candidate.Grid.mass,H] at p
  push_cast at p
  linarith only [p,Real.pi_gt_d20]

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
