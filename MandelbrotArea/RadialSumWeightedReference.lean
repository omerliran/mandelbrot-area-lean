module

public import MandelbrotArea.RadialSumWeightedModels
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
# A rational comparison function with one pole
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

@[expose] public def reference (t : ℝ) := π*(7*apery-8+t)*(16-t)/2/gap t
@[expose] public def ratio := (30*fourth-7*apery)/gap 0
@[expose] public def unitCost := π/(2*gap 0)
@[expose] public def base := unitCost*(7*apery-8)*16
@[expose] public def linear := unitCost*(24-7*apery)+ratio*base
@[expose] public def curve := linear*ratio-unitCost
@[expose] public def line (t : ℝ) := linear + curve*t/(1-ratio*t)

public lemma gap_eq (t : ℝ) : gap t = gap 0*(1-ratio*t) := by
  have g := gap_pos (t:=0) zero_le_one
  rw [ratio,mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ g.ne']
  unfold gap scale top
  ring

public lemma away (d : t ≤ 1) : 0 < 1-ratio*t := by
  have a := gap_pos d
  rw [gap_eq] at a
  exact pos_of_mul_pos_right a (gap_pos zero_le_one).le

public lemma reference_eq (d : t ≤ 1) :
    reference t = base + t*line t := by
  rw [reference,gap_eq]
  have a := away d
  rw [div_mul_eq_div_div,div_eq_iff a.ne',line,add_mul,mul_assoc t,add_mul,div_mul_cancel₀ _ a.ne']
  unfold curve linear base unitCost
  ring

public theorem zero_value : reference 0 = base := by
  rw [reference_eq zero_le_one,zero_mul,add_zero]

public theorem one_value : reference 1 = constantPart - 3*π/8 := by
  have g := gap_pos (t:=1) le_rfl
  have u := Affine.denominator
  unfold reference constantPart
  field_simp
  unfold gap scale top
  ring

public theorem difference (a : 0 ≤ t) (b : t ≤ 1) :
    masses 0 t-reference t = scale t/gap t * change t := by
  rw [masses_zero,formula a b,reference,add_div,add_sub_cancel_left]
  ring

public theorem same_sign (a : 0 ≤ t) (b : t ≤ 1) :
    (change t ≤ 0 ↔ masses 0 t-reference t ≤ 0) ∧
    (change t < 0 ↔ masses 0 t-reference t < 0) := by
  have g := div_pos (scale_pos b) (gap_pos b)
  rw [difference a b]
  constructor
  · simpa only [mul_zero] using (mul_le_mul_iff_right₀ g (b:=change t) (c:=0)).symm
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ g (b:=change t) (c:=0)).symm

end Weighted

end
end MandelbrotArea.Periods.RadialSum
