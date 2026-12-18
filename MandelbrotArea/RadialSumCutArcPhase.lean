module

public import MandelbrotArea.RadialSumCutCore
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Elementary phase derivative along the cardioid and the period-two circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace ArcArea

open Real (sin cos arccos arctan)
variable {t l θ : ℝ}

@[expose] public def scale (x y θ : ℝ) := x^2+y^2-2*x*y*cos θ

@[expose] public def flux (l x y θ : ℝ) := l*scale x y θ+y^2-x*y*cos θ

@[expose] public def phase (l x y θ : ℝ) := l*θ-arctan (y*sin θ/(x-y*cos θ))

@[expose] public def content (l x y θ : ℝ) :=
  (l*(x^2+y^2)+y^2)*θ-(2*l+1)*x*y*sin θ

@[expose] public def sample (l x y r θ : ℝ) :=
  min (r^2) (scale x y θ) * (flux l x y θ / scale x y θ)

@[expose] public def opening (x y r : ℝ) := arccos ((x^2+y^2-r^2)/(2*x*y))

@[expose] public def formula (l x y r : ℝ) :=
  content l x y (opening x y r) + r^2*(l*π-phase l x y (opening x y r))

public lemma scale_min (d : 0 < y) (h : y < x) (θ : ℝ) :
    (x-y)^2 ≤ scale x y θ := by
  rw [scale]
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ)
    (mul_pos (d.trans h) d).le]

public lemma scale_pos (d : 0 < y) (h : y < x) (θ : ℝ) : 0 < scale x y θ :=
  (sq_pos_of_pos (sub_pos.mpr h)).trans_le (scale_min d h θ)

public lemma base_pos (d : 0 < y) (h : y < x) (θ : ℝ) : 0 < x-y*cos θ :=
  sub_pos.mpr ((mul_le_of_le_one_right d.le (Real.cos_le_one θ)).trans_lt h)

public lemma scale_eq (x y θ : ℝ) :
    scale x y θ = (x-y*cos θ)^2+(y*sin θ)^2 := by
  rw [scale]
  linear_combination -y^2 * Real.sin_sq_add_cos_sq θ

public lemma content_deriv (l x y θ : ℝ) :
    HasDerivAt (content l x y) (flux l x y θ) θ := by
  refine (((hasDerivAt_id' θ).const_mul (l*(x^2+y^2)+y^2)).sub
    ((Real.hasDerivAt_sin θ).const_mul ((2*l+1)*x*y))).congr_deriv ?_
  rw [flux,scale]
  ring

public lemma phase_deriv (d : 0 < y) (h : y < x) (l θ : ℝ) :
    HasDerivAt (phase l x y) (flux l x y θ / scale x y θ) θ := by
  have b := base_pos d h θ
  have u := (((Real.hasDerivAt_sin θ).const_mul y).div
    (((Real.hasDerivAt_cos θ).const_mul y).const_sub x) b.ne').arctan
  refine (((hasDerivAt_id' θ).const_mul l).sub u).congr_deriv ?_
  have k := scale_pos d h θ
  have e : 1+(y*sin θ/(x-y*cos θ))^2 = scale x y θ / (x-y*cos θ)^2 := by
    rw [scale_eq]
    field_simp
  have v : y*cos θ*(x-y*cos θ)-y*sin θ * -(y * -sin θ) = x*y*cos θ-y^2 := by
    linear_combination -y^2 * Real.sin_sq_add_cos_sq θ
  simp only [Pi.div_apply,e,v,flux]
  field_simp
  ring

end ArcArea

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
