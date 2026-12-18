module

public import MandelbrotArea.RadialSumDeformMean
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
# The effective complex variable of a scaled diagonal
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

open Real (circleAverage)
variable {u v : ℂ}

@[expose] public def argument (a v : ℂ) := a * conj (v*a)

public lemma argument_pow (a v : ℂ) (p : ℕ) :
    argument (a^p) (v^p) = argument a v ^ p := by
  rw [argument,argument,mul_pow,← mul_pow,map_pow]

public lemma argument_norm (a : ℂ) (h : ‖v‖ = 1) : ‖argument a v‖ = ‖a‖^2 := by
  simp [argument,h,sq]

public lemma argument_inside (t : Inside a) (h : ‖v‖ = 1) : Inside (argument a v) :=
  ⟨mul_ne_zero t.1 ((map_ne_zero _).mpr (t.turn h).1),
    (argument_norm a h).trans_le (pow_le_one₀ (norm_nonneg _) t.2)⟩

public lemma argument_one (a : ℂ) : argument a 1 = (↑(‖a‖^2):ℂ) := by
  rw [argument,one_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq]

public lemma argument_rotate (a u v : ℂ) :
    argument a (u*v) = argument a v * conj u := by
  rw [argument,argument,mul_assoc u,map_mul,mul_right_comm]
  ring

public lemma argument_circle (a v : ℂ) (t : ‖z‖ = 1) :
    argument (a*z) v = argument a v := by
  rw [argument,argument,← mul_assoc v,map_mul,mul_mul_mul_comm a z,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,t,one_pow,Complex.ofReal_one,mul_one]

@[expose] public def form (j : ℕ) (f : ℂ → ℂ) (a v : ℂ) :=
  circleAverage (fun z ↦ (((argument a v)^j)⁻¹ * ((a*z)*deriv f (a*z) - j*f (a*z))) *
    conj (f (v*(a*z)))) 0 1

public theorem spectrum (j : ℕ) (h : AnalyticOnNhd ℂ f (closedBall 0 1))
    (t : Inside a) (y : ‖v‖ = 1) :
    HasSum (fun k ↦ argument a v ^ k / argument a v ^ j * energy j f k)
      (form j f a v) := by
  have s (z : ℂ) (l : ‖z‖ = 1) :
      HasSum (fun k : ℕ ↦ (((argument a v)^j)⁻¹ * ((k:ℂ)-j) * coeff f k * a^k) * z^k)
        (((argument a v)^j)⁻¹ * ((a*z)*deriv f (a*z) - j*f (a*z))) := by
    have b := t.bound l.le
    refine (((deriv_series h b).sub ((analytic_series h b).mul_left (j:ℂ))).mul_left
      ((argument a v)^j)⁻¹).congr_fun fun k ↦ ?_
    rw [mul_pow]
    ring
  have w (z : ℂ) (l : ‖z‖ = 1) :
      HasSum (fun k : ℕ ↦ (coeff f k * (v*a)^k) * z^k) (f (v*(a*z))) := by
    rw [← mul_assoc v]
    refine (analytic_series h ((t.turn y).bound l.le)).congr_fun fun k ↦ ?_
    rw [mul_pow (v*a),mul_assoc]
  refine (cross s w).congr_fun fun k ↦ ?_
  rw [map_mul,energy,argument,mul_pow,map_pow]
  ring

public lemma root_action (j k : ℕ) (a v : ℂ) (h : ‖u‖ = 1) :
    argument a (u*v)^k / argument a (u*v)^j =
      (u^j * conj (u^k)) * (argument a v^k / argument a v^j) := by
  rw [argument_rotate,mul_pow,mul_pow,div_eq_mul_inv,mul_inv,← map_pow,← map_pow]
  have e : ‖u^j‖ = 1 := by rw [norm_pow,h,one_pow]
  rw [← Complex.inv_eq_conj e,inv_inv]
  ring

public theorem projected (j : ℕ) (h : AnalyticOnNhd ℂ f (closedBall 0 1))
    (t : Inside a) (y : ‖v‖ = 1) (u : 0 < d) :
    HasSum (fun k ↦ argument a v ^ k / argument a v ^ j * selected d j f k)
      (RadialSum.average d (fun x ↦ form j f a (x*v))) := by
  have b (i : ℕ) (_ : i ∈ Finset.range d) :=
    spectrum j h t (show ‖rotor d ^ i * v‖ = 1 by rw [norm_mul,unit u,y,one_mul])
  refine ((hasSum_sum b).div_const (d:ℂ)).congr_fun fun k ↦ ?_
  simp only [fun i ↦ root_action j k a v (unit u i),← Finset.sum_mul]
  rw [mixed_mode u,selected]
  split
  · have e : (d:ℂ) ≠ 0 := by exact_mod_cast u.ne'
    field_simp
  simp

public lemma full_angle (j : ℕ) (h : AnalyticOnNhd ℂ f (closedBall 0 1))
    (t : Inside a) : circleAverage (form j f a) 0 1 = 0 := by
  let A := fun k ↦ argument a 1 ^ k / argument a 1 ^ j * energy j f k
  let F := fun k ↦ mode j k (A k)
  have y (z : ℂ) (u : ‖z‖ = 1) : HasSum (fun k ↦ F k z) (form j f a z) := by
    refine (spectrum j h t u).congr_fun fun k ↦ ?_
    have v := root_action j k a 1 u
    rw [mul_one] at v
    rw [v]
    dsimp only [F,mode,A]
    ring
  have v : Summable (fun k ↦ ‖A k‖) := (spectrum j h t norm_one).summable.norm
  have c (k : ℕ) : Continuous (F k) := by unfold F mode; fun_prop
  have b (k : ℕ) (z : ℂ) (u : ‖z‖ = 1) : ‖F k z‖ ≤ ‖A k‖ := by simp [F,mode,u]
  have w : ContinuousOn (form j f a) (Metric.sphere 0 1) := by
    refine (continuousOn_tsum (f:=F) (s:=Metric.sphere (0:ℂ) 1)
      (fun i ↦ (c i).continuousOn) v (fun i z e ↦ b i z (mem_sphere_zero_iff_norm.mp e))).congr ?_
    exact fun z l ↦ (y z (mem_sphere_zero_iff_norm.mp l)).tsum_eq.symm
  refine (Moving.integrate_series v c w y b).unique (hasSum_zero.congr_fun fun k ↦ ?_)
  rw [show F k = mode j k (A k) from rfl,Moving.average_mode]
  split
  next e => simp [A,energy,e]
  rfl

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
