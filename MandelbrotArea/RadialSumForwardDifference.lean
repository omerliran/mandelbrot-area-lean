module

public import MandelbrotArea.RadialSumForwardPower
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
# Recovering reciprocal powers by a finite difference identity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open Rotation

public theorem regress {A : ℕ → ℂ} (d : Degree n A) (t : ∀ i ≤ n, A (i+k) = 0) :
    A 0 = 0 := by
  induction n generalizing A k with
  | zero => exact (d k).symm.trans (by simpa using t 0 le_rfl)
  | succ n ih =>
    have b (i : ℕ) (e : i ≤ n) : delta A (i+k) = 0 := by
      rw [delta,add_right_comm,t (i+1) (by omega),t i (by omega),sub_self]
    have w (i : ℕ) (l : i ≤ k) : delta A i = 0 := by
      have v := (show Degree n (delta A) from d).translate i
      have h (j : ℕ) (u : j ≤ n) : delta A (j+(k-i)+i) = 0 := by
        rw [add_assoc,Nat.sub_add_cancel l,b _ u]
      simpa using ih v (k:=k-i) h
    have y (j : ℕ) (l : j ≤ k) : A j = A 0 := by
      induction j with
      | zero => rfl
      | succ j h => exact (sub_eq_zero.mp (w _ (by omega : j ≤ k))).trans (h (by omega))
    exact (y _ le_rfl).symm.trans (by simpa using t 0 (by omega))

public lemma power_degree {A : ℕ → ℂ} (d : Degree 1 A) (n : ℕ) :
    Degree n (fun i ↦ A i ^ n) := by
  induction n with
  | zero => simpa using Degree.constant 0 1
  | succ n ih => exact (ih.mul d).congr fun _ ↦ pow_succ _ _

public lemma affine_degree (a b : ℂ) : Degree 1 (fun i : ℕ ↦ a+b*i) := by
  refine ((Degree.constant 1 (a-b)).add (Degree.linear.scale b)).congr fun i ↦ ?_
  ring

public lemma model_degree (n k : ℕ) :
    Degree n (fun i : ℕ ↦ model n ((i:ℂ)-k)) := by
  have d := power_degree (affine_degree (2+2*k) (-2)) n
  have e := power_degree (affine_degree (2+k) (-1)) n
  refine (d.sub e).congr fun i ↦ ?_
  rw [model]
  congr 2 <;> ring

public lemma weighted_degree (h : AnalyticAt ℂ f 0) (u : f 0 = 1) (k n : ℕ) :
    Degree n (fun i ↦ coeff (fun c ↦ f c^i * (f c)⁻¹^k) n) := by
  have v := (h.fun_inv (show f 0 ≠ 0 by rw [u]; norm_num)).fun_pow k
  have w (j : ℕ) (e : j ∈ Finset.range (n+1)) :=
    ((Rotation.powers h u j).mono (Nat.le_of_lt_succ (Finset.mem_range.mp e))).scale
      (coeff (fun c ↦ (f c)⁻¹^k) (n-j))
  refine (Degree.sum _ w).congr fun i ↦ ?_
  rw [coeff_mul (h.fun_pow i) v]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
