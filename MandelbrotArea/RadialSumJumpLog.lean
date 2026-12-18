module

public import MandelbrotArea.RadialSumJumpDifference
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
# The logarithmic and reciprocal-logarithmic probes have the required discontinuities
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Jump

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ}

@[expose] public def jump : ℂ := 2 * π * Complex.I

public theorem on_cut (z : ℂ) : (-z).arg = π ↔ Positive z := by
  rw [Complex.arg_eq_pi_iff,Complex.neg_re,Complex.neg_im,neg_lt_zero,neg_eq_zero]
  constructor
  · intro e
    exact ⟨z.re,e.1,Complex.ext rfl (by rw [e.2,Complex.ofReal_im])⟩
  rintro ⟨r,e,rfl⟩
  exact ⟨e,rfl⟩

public theorem jump_eq (z : ℂ) :
    logarithm z - reflect logarithm z = jump * axis z := by
  rw [axis]
  split
  next e =>
    have h := (on_cut z).mpr e
    rw [reflect,logarithm,logarithm,←map_neg,jump,mul_one]
    apply Complex.ext
    · simp [Complex.log_re]
    have u : conj z = z := by
      obtain ⟨r,_,rfl⟩ := e
      exact Complex.conj_ofReal r
    simp [Complex.log_im,h,u]
    ring
  next e =>
    have h := mt (on_cut z).mp e
    rw [reflect,logarithm,logarithm,←map_neg,Complex.log_conj _ h,Complex.conj_conj,
      sub_self,mul_zero]

public theorem probe : IsJump logarithm axis jump := by
  refine ⟨log_probe,fun z _ ↦ jump_eq z,?_⟩
  intro p a v t e u
  rw [mean_axis _ t e,ite_eq_right u]

@[expose] public def logOver (z : ℂ) := logarithm z * z⁻¹

public theorem reciprocal : IsJump logOver marked jump := by
  refine ⟨log_probe.mul reciprocal_probe,?_,?_⟩
  · intro z _
    rw [reflect,logOver,logOver,map_mul,map_inv₀,
      Complex.conj_conj,←sub_mul,←reflect,jump_eq,marked,mul_assoc]
  intro p a v t e u
  rw [marked_mean _ t e,ite_eq_right (fun h ↦ u h.1)]

public theorem imaginary (l : IsJump f g jump) (n : ℕ) (t : Inside a) (e : conj a=a) :
    ((Deform.moment n f a 1).im:ℂ) = π * Deform.moment n g a 1 := by
  have h := l.moment n t e
  rw [Complex.sub_conj,jump,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
  apply mul_left_cancel₀ (show (2:ℂ)*Complex.I ≠ 0 from mul_ne_zero (by norm_num) Complex.I_ne_zero)
  linear_combination h

public theorem channel_eq (l : IsJump f g jump) (t : q.Prime) (n : ℕ) :
    ((channelAt q n f).im:ℂ) = π * channelAt q n g := by
  rw [channelAt,channelAt]
  split
  · exact imaginary l n (radius_inside t.pos) (Complex.conj_ofReal _)
  simp

end TracePair.Jump

end
end MandelbrotArea.Periods.RadialSum
