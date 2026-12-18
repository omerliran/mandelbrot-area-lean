module

public import MandelbrotArea.RadialSumRotationProjection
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
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# A rotated Parseval identity with a shifted frequency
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

open Real (circleAverage)

public lemma analytic_series (h : AnalyticOnNhd ℂ f (closedBall 0 1)) (t : ‖w‖ ≤ 1) :
    HasSum (fun k ↦ coeff f k * w^k) (f w) := by
  obtain ⟨δ,y,b⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ f) (fun z e ↦ h z e)
  rw [thickening_closedBall y zero_le_one] at b
  have g : AnalyticOnNhd ℂ f (ball 0 (δ+1)) := fun _ e ↦ b e
  refine (Complex.hasSum_taylorSeries_on_ball g.differentiableOn
    (mem_ball_zero_iff.mpr (t.trans_lt (lt_add_of_pos_left _ y)))).congr_fun fun i ↦ ?_
  simp only [coeff,sub_zero,smul_eq_mul]
  ring

public lemma deriv_series (h : AnalyticOnNhd ℂ f (closedBall 0 1)) (t : ‖w‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ k * coeff f k * w^k) (w * deriv f w) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,Nat.cast_zero,zero_mul,zero_mul,sub_zero]
  have d : AnalyticOnNhd ℂ (deriv f) (closedBall 0 1) := fun _ e ↦ (h _ e).deriv
  refine ((analytic_series d t).mul_left w).congr_fun fun k ↦ ?_
  rw [Nat.cast_succ,Reversion.diff,pow_succ]
  ring

public theorem cross {A B : ℕ → ℂ}
    (u : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i ↦ A i * z^i) (f z))
    (v : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i ↦ B i * z^i) (g z)) :
    HasSum (fun i ↦ A i * conj (B i))
      (circleAverage (fun z ↦ f z * conj (g z)) 0 1) := by
  let F := fun (ij : ℕ × ℕ) ↦ mode ij.1 ij.2 (A ij.1 * conj (B ij.2))
  let G := fun z ↦ f z * conj (g z)
  have r : Summable A := by simpa using (u _ norm_one).summable
  have s : Summable B := by simpa using (v _ norm_one).summable
  have h := r.norm.mul_of_nonneg s.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have c (i : ℕ × ℕ) : Continuous (F i) := by unfold F mode; fun_prop
  have b (i : ℕ × ℕ) (z : ℂ) (l : ‖z‖ = 1) : ‖F i z‖ ≤ ‖A i.1‖ * ‖B i.2‖ := by
    simp [F,mode,l]
  have y (z : ℂ) (l : ‖z‖ = 1) : HasSum (fun i ↦ F i z) (G z) := by
    have a := u z l
    have d := Complex.hasSum_conj'.mpr (v z l)
    refine (a.mul d (summable_mul_of_summable_norm a.summable.norm d.summable.norm)).congr_fun ?_
    intro i
    dsimp only [F,mode]
    rw [map_mul]
    ring
  have t : ContinuousOn G (Metric.sphere 0 1) := by
    refine (continuousOn_tsum (f:=F) (s:=Metric.sphere 0 1)
      (fun i ↦ (c i).continuousOn) h (fun i z e ↦ b i z (mem_sphere_zero_iff_norm.mp e))).congr ?_
    exact fun z l ↦ (y z (mem_sphere_zero_iff_norm.mp l)).tsum_eq.symm
  have a := Moving.integrate_series h c t y b
  simp only [F,Moving.average_mode] at a
  refine a.prod_fiberwise ?_
  intro i
  refine (hasSum_ite_eq' i (A i * conj (B i))).congr_fun fun j ↦ ?_
  by_cases d : i = j
  · simp [d]
  simp [d]

@[expose] public def normPair (j : ℕ) (f : ℂ → ℂ) (a : ℂ) :=
  circleAverage (fun z ↦ (a^j * (z*deriv f z - j*f z)) * conj (f (a*z))) 0 1

@[expose] public def energy (j : ℕ) (f : ℂ → ℂ) (k : ℕ) :=
  ((k:ℂ)-j)*coeff f k * conj (coeff f k)

public theorem parseval (j : ℕ) (h : AnalyticOnNhd ℂ f (closedBall 0 1)) (u : ‖a‖ = 1) :
    HasSum (fun k ↦ a^j * conj (a^k) * energy j f k) (normPair j f a) := by
  have v (z : ℂ) (l : ‖z‖ = 1) :
      HasSum (fun k : ℕ ↦ (a^j * ((k:ℂ)-j) * coeff f k) * z^k)
        (a^j * (z*deriv f z - j*f z)) := by
    refine (((deriv_series h l.le).sub ((analytic_series h l.le).mul_left (j:ℂ))).mul_left
      (a^j)).congr_fun fun k ↦ ?_
    ring
  have w (z : ℂ) (l : ‖z‖ = 1) :
      HasSum (fun k : ℕ ↦ (coeff f k * a^k) * z^k) (f (a*z)) := by
    refine (analytic_series h (rotate u l.le)).congr_fun fun k ↦ ?_
    rw [mul_pow,mul_assoc]
  refine (cross v w).congr_fun fun k ↦ ?_
  rw [map_mul,energy]
  ring

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
