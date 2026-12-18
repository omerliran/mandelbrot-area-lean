module

public import MandelbrotArea.RadialSumCuspBlowup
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
# The damped energy of a single angular mode
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def mode (q : ℕ) (x : ℝ) (j : ℕ) :=
  ∑' m, (x^2)^m * energy q j m

public lemma mode_nonneg (q : ℕ) (x : ℝ) (j : ℕ) : 0 ≤ mode q x j :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (energy_nonneg _ _ _)

public lemma mode_zero (q : ℕ) (x : ℝ) : mode q x 0 = 0 := by simp [mode,energy]

public lemma mode_series (t : q.Prime) (h : x ∈ Ioo 0 1) (j : ℕ) :
    Summable (fun m ↦ (x^2)^m * energy q j m) := by
  have y : ‖x^2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_lt_one₀ h.1.le h.2 (by decide)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (energy_nonneg _ _ _))
    (fun m ↦ ?_) (summable_pow_mul_geometric_of_norm_lt_one 1 y)
  rw [pow_one,mul_comm _ ((x^2)^m)]
  exact mul_le_mul_of_nonneg_left (energy_bound t _ m) (by positivity)

@[expose] public def arg (q : ℕ) (x : ℝ) (z : ℂ) := (floorRadius q:ℂ)*x*z

public lemma arg_norm (t : q.Prime) (h : x ∈ Ioo 0 1) (e : ‖z‖ = 1) :
    ‖arg q x z‖ < 1/4 := by
  rw [arg,norm_mul,e,mul_one,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (floor_pos t.pos).le,Real.norm_of_nonneg h.1.le]
  exact (mul_le_of_le_one_right (floor_pos t.pos).le h.2.le).trans_lt (floor_lt t)

@[expose] public def F (q j : ℕ) (x : ℝ) (z : ℂ) := low j (arg q x z)/(amp q:ℂ)^j
@[expose] public def D (q j : ℕ) (x : ℝ) (z : ℂ) :=
  arg q x z * deriv (low j) (arg q x z) / (amp q:ℂ)^j / j

public lemma F_series (t : q.Prime) (h : x ∈ Ioo 0 1) (u : 0 < j) (e : ‖z‖ = 1) :
    HasSum (fun m ↦ ((prob q j m:ℂ)*(x:ℂ)^m)*z^m) (F q j x z) := by
  refine ((eval_series (f:=low j) (fun z h ↦ low_analytic h j)
    (arg_norm t h e)).div_const ((amp q:ℂ)^j)).congr_fun fun m ↦ ?_
  rw [prob_eq q m u,arg,mul_pow,mul_pow]
  ring

public lemma D_series (t : q.Prime) (h : x ∈ Ioo 0 1) (u : 0 < j) (e : ‖z‖ = 1) :
    HasSum (fun m : ℕ ↦ (m*(prob q j m:ℂ)*(x:ℂ)^m/(j:ℂ))*z^m) (D q j x z) := by
  refine (((Endpoint.deriv_series' (f:=low j) (fun z h ↦ low_analytic h j)
    (arg_norm t h e)).div_const ((amp q:ℂ)^j)).div_const (j:ℂ)).congr_fun fun m ↦ ?_
  rw [prob_eq q m u,arg,mul_pow,mul_pow]
  ring

public theorem parseval (t : q.Prime) (h : x ∈ Ioo 0 1) (u : 0 < j) :
    (mode q x j:ℂ) = circleAverage (fun z ↦ D q j x z * conj (F q j x z)) 0 1 := by
  have y := Rotation.cross (f:=D q j x) (g:=F q j x)
    (A:=fun m : ℕ ↦ m*(prob q j m:ℂ)*(x:ℂ)^m/(j:ℂ))
    (B:=fun m ↦ (prob q j m:ℂ)*(x:ℂ)^m) (fun _ e ↦ D_series t h u e)
    (fun _ e ↦ F_series t h u e)
  rw [mode,Complex.ofReal_tsum,←y.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl|v
  · simp [energy]
  rw [energy,prob,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_ofReal]
  push_cast
  rw [pow_right_comm (x:ℂ)]
  field_simp

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
