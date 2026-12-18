module

public import MandelbrotArea.RadialSumExteriorAll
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
# The angular square mean of the full multiplier resolvent
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Exterior

open Susceptibility
open Lauricella (K)

open Real (circleAverage)

public lemma mode_pair (A : ℕ → ℂ) (z : ℂ) (i : ℕ × ℕ) :
    mode (i.1+1) (i.2+1) (A i.1 * conj (A i.2)) z =
      (A i.1*z^(i.1+1))*conj (A i.2*z^(i.2+1)) := by
  rw [mode,map_mul]
  ring

set_option maxHeartbeats 500000 in
public theorem parseval {A : ℕ → ℂ} (s : Summable (fun i ↦ ‖A i‖))
    (e : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i ↦ A i * z^(i+1)) (f z)) :
    HasSum (fun i ↦ (↑(‖A i‖^2):ℂ))
      (circleAverage (fun z ↦ (↑(‖f z‖^2):ℂ)) 0 1) := by
  let F := fun (ij : ℕ × ℕ) ↦ mode (ij.1+1) (ij.2+1) (A ij.1 * conj (A ij.2))
  let G := fun z ↦ (↑(‖f z‖^2):ℂ)
  have h := s.mul_of_nonneg s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have v (i : ℕ × ℕ) : Continuous (F i) := by unfold F mode; fun_prop
  have b (i : ℕ × ℕ) (z : ℂ) (l : ‖z‖ = 1) : ‖F i z‖ ≤ ‖A i.1‖ * ‖A i.2‖ := by
    simp [F,mode,l]
  have y (z : ℂ) (l : ‖z‖ = 1) : HasSum (fun i ↦ F i z) (G z) := by
    have a := e z l
    have c := Complex.hasSum_conj'.mpr a
    unfold G
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    refine (a.mul c (summable_mul_of_summable_norm a.summable.norm c.summable.norm)).congr_fun ?_
    intro i
    exact mode_pair A z i
  have c : ContinuousOn G (Metric.sphere 0 1) := by
    refine (continuousOn_tsum (f:=F) (s:=Metric.sphere 0 1)
      (fun i ↦ (v i).continuousOn) h (fun i z e ↦ b i z (mem_sphere_zero_iff_norm.mp e))).congr ?_
    exact fun z l ↦ (y z (mem_sphere_zero_iff_norm.mp l)).tsum_eq.symm
  have a := Moving.integrate_series h v c y b
  simp only [F,Moving.average_mode,Nat.add_right_cancel_iff] at a
  refine a.prod_fiberwise ?_
  intro i
  refine (hasSum_ite_eq' i (↑(‖A i‖^2):ℂ)).congr_fun fun j ↦ ?_
  by_cases d : i = j
  · simp [d,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [d]

public theorem angular_series (a : 2 < r) (l : ‖w‖ ≤ 1) (h : ‖z‖ = 1) :
    HasSum (fun j ↦ (velocity j w * (r:ℂ)⁻¹^(j+1)) * z^(j+1)) (total (r*conj z) w) := by
  have d : 2 < ‖(r:ℂ)*conj z‖ := by
    rwa [norm_mul,Complex.norm_conj,h,mul_one,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  refine (expansion d l).congr_fun fun j ↦ ?_
  rw [← Complex.inv_eq_conj h,mul_inv,inv_inv,mul_pow,mul_assoc]

public theorem square_mean (a : 2 < r) (l : ‖w‖ ≤ 1) :
    HasSum (fun j ↦ (↑(‖velocity j w‖^2 * (r^2)⁻¹^(j+1)):ℂ))
      (circleAverage (fun z ↦ (↑(‖total (r*conj z) w‖^2):ℂ)) 0 1) := by
  have b := angular_series a l (norm_one (α:=ℂ))
  simp only [one_pow,mul_one] at b
  refine (parseval b.summable.norm (fun z ↦ angular_series a l)).congr_fun fun j ↦ ?_
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by linarith),
    mul_pow,inv_pow,inv_pow,inv_pow,pow_right_comm]

end TracePair.Exterior

end
end MandelbrotArea.Periods.RadialSum
