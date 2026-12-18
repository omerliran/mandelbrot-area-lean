module

public import MandelbrotArea.RadialSumChebyshevLog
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
# Rotation averages of logarithmic primitives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Chebyshev

open Susceptibility
open Lauricella (K)

@[expose] public def grouped (p q : ℕ) (c z : ℂ) :=
  ∑ i ∈ Finset.range q, primitive p c (turn q i z)

public theorem grouped_sum (h : Repelling c) (t : 0 < p) (u : 0 < q) (l : ‖z‖ ≤ 1) :
    HasSum (fun k ↦ if q ∣ k+1 then
      -exactPower p (k+1) c * z^(k+1) * q / (k+1:ℂ) / p else 0)
      (grouped p q c z) := by
  have s (i : ℕ) (_ : i ∈ Finset.range q) := primitive_series h t (turn_bound u l i)
  refine (hasSum_sum s).congr_fun fun k ↦ ?_
  simp only [turn,mul_pow,← mul_assoc,← Finset.sum_div]
  rw [← Finset.mul_sum,Affine.roots_moment u]
  split
  · rfl
  simp

public theorem grouped_projected (h : Repelling c) (t : 0 < p) (u : 0 < q) (l : ‖z‖ ≤ 1) :
    HasSum (fun k ↦ -exactPower p (q*(k+1)) c * z^(q*(k+1)) / (k+1:ℂ) / p)
      (grouped p q c z) := by
  let f := fun k : ℕ ↦ q*(k+1)-1
  have y (i : ℕ) : f i + 1 = q*(i+1) :=
    Nat.sub_add_cancel (Nat.mul_pos u (Nat.succ_pos i))
  have v : Injective f := by
    intro i k e
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left u (by rw [← y,← y,e]))
  have a (m : ℕ) (d : m ∉ range f) :
      (if q ∣ m+1 then -exactPower p (m+1) c * z^(m+1) * q / (m+1:ℂ) / p else 0) = 0 := by
    apply ite_eq_right
    rintro ⟨k,e⟩
    cases k with
    | zero => simp at e
    | succ k => exact d ⟨k,by rw [show f k = q*(k+1)-1 from rfl,← e,Nat.add_sub_cancel]⟩
  refine ((v.hasSum_iff a).mpr (grouped_sum h t u l)).congr_fun fun i ↦ ?_
  rw [comp_apply,← Nat.cast_succ (f i),Nat.succ_eq_add_one,y,ite_eq_left (dvd_mul_right _ _),Nat.cast_mul,Nat.cast_succ]
  have e : (q:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  field_simp

@[expose] public def logEntry (c z : ℂ) (q n p : ℕ) :=
  -cell c q n p * z^(q*n) / (n:ℂ)

public theorem grouped_period (h : Repelling c) (u : 0 < q) (l : ‖z‖ ≤ 1) (p : ℕ) :
    HasSum (fun n ↦ logEntry c z q n p) (grouped p q c (z^p)) := by
  rcases p with _|p
  · simp only [grouped,primitive,Nat.cast_zero,div_zero,Finset.sum_const_zero]
    exact hasSum_zero.congr_fun fun n ↦ by simp [logEntry,cell]
  let f := fun k : ℕ ↦ (p+1)*(k+1)
  have t := Nat.succ_pos p
  have v : Injective f := fun _ _ d ↦ Nat.succ.inj (Nat.eq_of_mul_eq_mul_left t d)
  apply (v.hasSum_iff _).mp
  · have b : ‖z^(p+1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l
    refine (grouped_projected h t u b).congr_fun fun k ↦ ?_
    have a : p+1 ∈ ((p+1)*(k+1)).divisors := Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _,(Nat.mul_pos t (Nat.succ_pos k)).ne'⟩
    have d : (p+1)*(k+1)*q/(p+1) = q*(k+1) := by
      rw [mul_assoc,Nat.mul_div_cancel_left _ t,mul_comm]
    simp only [comp_apply,f,logEntry,cell,ite_eq_left a,d,mul_left_comm q (p+1),← pow_mul,
      Nat.cast_mul,Nat.cast_succ]
    rw [div_div,mul_comm (k+1:ℂ)]
  intro m d
  rw [logEntry,cell,ite_eq_right,neg_zero,zero_mul,zero_div]
  intro e
  obtain ⟨⟨r,rfl⟩,s⟩ := Nat.mem_divisors.mp e
  obtain _|r := r
  · exact s (Nat.mul_zero _)
  exact d ⟨r,rfl⟩

end TracePair.Chebyshev

end
end MandelbrotArea.Periods.RadialSum
