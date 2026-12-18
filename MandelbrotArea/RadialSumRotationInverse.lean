module

public import MandelbrotArea.RadialSumRotationRegular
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
# Root filtering of all inverse moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

@[expose] public def scale (j : ℕ) := -(π:ℂ)/(j+1:ℂ)

public lemma inverse_particle (j : ℕ) (U : ↑components) (b : z ≠ 0) :
    Product.particle (inverseMoment j) w U z =
      (π:ℂ)*w*(deriv (extended U) w * inverseMoment j (extended U w)) * conj (z⁻¹^(j+1)) := by
  rw [Product.particle,inverseMoment,inverseMoment,mul_inv,mul_pow,map_pow,map_inv₀,
    pow_succ (conj z)⁻¹ (j+1)]
  have y := (map_ne_zero (starRingEnd ℂ)).mpr b
  field_simp

public lemma inverse_slice (j p : ℕ) (h : ‖a‖ = 1) (t : ‖w‖ = 1) :
    slice p a (inverseMoment j) w =
      scale j * ((a ^ shift j p * (w*deriv (regular j p) w - shift j p * regular j p w)) *
        conj (regular j p (a*w))) := by
  have v : ‖a*w‖ = 1 := by rw [norm_mul,h,t,one_mul]
  rw [norm_eq j p t h,(invTrace_deriv j p t).deriv]
  have y (U V : ↑components) := inverse_particle j U (w:=w) (point_ne V v)
  simp only [slice,y,← Finset.mul_sum,← Finset.sum_mul]
  rw [invTrace,map_sum,scale]
  have r : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  unfold LogMean.Common.value
  field_simp

public lemma inverse_mean (j p : ℕ) (h : ‖a‖ = 1) :
    mean p (inverseMoment j) a = scale j * normPair (shift j p) (regular j p) a := by
  rw [mean,normPair,← smul_eq_mul,← Real.circleAverage_fun_smul]
  apply Real.circleAverage_congr_sphere
  intro z e
  exact inverse_slice j p h (by simpa using e)

public theorem inverse_kernel (j p : ℕ) (t : 0 < d) :
    kernel p d (inverseMoment j) =
      scale j * RadialSum.average d (normPair (shift j p) (regular j p)) := by
  rw [kernel,RadialSum.average,RadialSum.average,Finset.sum_congr rfl
    (fun i _ ↦ inverse_mean j p (unit t i)),← Finset.mul_sum,mul_div_assoc]

@[expose] public def row (j p k : ℕ) := coeff (regular j p) (k + shift j p)

@[expose] public def polar (j p d : ℕ) := principal d (shift j p) (regular j p)

public theorem inverse_series (j p : ℕ) (t : 0 < d) :
    HasSum (fun k : ℕ ↦ scale j * (↑(d*k)*row j p (d*k) * conj (row j p (d*k))))
      (kernel p d (inverseMoment j) - scale j * polar j p d) := by
  rw [inverse_kernel j p t,← mul_sub]
  exact (positive_series t _ (regular_holomorphic j p)).mul_left _

public lemma polar_zero (h : p ≠ 1) (j d : ℕ) : polar j p d = 0 := by
  simp [polar,principal,shift,h,selected,energy]

public lemma polar_support (h : j+1 < d) (p : ℕ) : polar j p d = 0 := by
  by_cases u : p = 1
  · rw [polar,principal,shift,ite_eq_left u]
    refine Finset.sum_eq_zero fun k e ↦ ?_
    have y := Finset.mem_range.mp e
    rw [selected]
    split_ifs with b
    · have r : separation (j+1) k = 0 := Nat.eq_zero_of_dvd_of_lt b
        (by unfold separation; omega)
      have x : k = j+1 := by unfold separation at r; omega
      simp [energy,x]
    rfl
  exact polar_zero u _ _

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
