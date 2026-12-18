module

public import MandelbrotArea.RadialSumChebyshevIndex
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
# The multiplier Fourier projection of the exact power trace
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

@[expose] public def turn (q i : ℕ) (z : ℂ) := z * rotor q ^ i

public lemma turn_bound (h : 0 < q) (l : ‖z‖ ≤ 1) (i : ℕ) :
    ‖turn q i z‖ ≤ 1 := by rwa [turn,norm_mul,unit h,mul_one]

@[expose] public def rate (p q : ℕ) (c z : ℂ) :=
  (∑ i ∈ Finset.range q, turn q i z * (p:ℂ) * Exterior.block p c (turn q i z)) / (q:ℂ)

public theorem filtered_sum (h : Repelling c) (t : 0 < p) (u : 0 < q) (l : ‖z‖ ≤ 1) :
    HasSum (fun k ↦ if q ∣ k+1 then exactPower p (k+1) c * z^(k+1) else 0)
      (rate p q c z) := by
  have s (i : ℕ) (_ : i ∈ Finset.range q) :
      HasSum (fun k ↦ exactPower p (k+1) c * (turn q i z)^(k+1))
        (turn q i z * (p:ℂ) * Exterior.block p c (turn q i z)) := by
    have v := turn_bound u l i
    rw [mul_assoc,formula h t v]
    rw [mul_comm (turn q i z) (Exterior.resolvent _ _ _)]
    refine ((Exterior.resolvent_series h t v).mul_right _).congr_fun fun k ↦ ?_
    rw [pow_succ,mul_assoc]
  refine ((hasSum_sum s).div_const (q:ℂ)).congr_fun fun k ↦ ?_
  simp only [turn,mul_pow,← mul_assoc]
  rw [← Finset.mul_sum,Affine.roots_moment u]
  split
  · rw [mul_div_cancel_right₀ _ (by exact_mod_cast u.ne')]
  simp

public theorem projected (h : Repelling c) (t : 0 < p) (u : 0 < q) (l : ‖z‖ ≤ 1) :
    HasSum (fun k ↦ exactPower p (q*(k+1)) c * z^(q*(k+1)))
      (rate p q c z) := by
  let f := fun k : ℕ ↦ q*(k+1)-1
  have y (i : ℕ) : f i + 1 = q*(i+1) :=
    Nat.sub_add_cancel (Nat.mul_pos u (Nat.succ_pos i))
  have v : Injective f := by
    intro i k e
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left u (by rw [← y,← y,e]))
  have a (m : ℕ) (d : m ∉ range f) :
      (if q ∣ m+1 then exactPower p (m+1) c * z^(m+1) else 0) = 0 := by
    apply ite_eq_right
    rintro ⟨k,e⟩
    cases k with
    | zero => simp at e
    | succ k => exact d ⟨k,by rw [show f k = q*(k+1)-1 from rfl,← e,Nat.add_sub_cancel]⟩
  refine ((v.hasSum_iff a).mpr (filtered_sum h t u l)).congr_fun fun i ↦ ?_
  rw [comp_apply,y,ite_eq_left (dvd_mul_right _ _)]

@[expose] public def summand (c z : ℂ) (q n p : ℕ) :=
  cell c q n p * z^(q*n)

public theorem by_period (h : Repelling c) (u : 0 < q) (l : ‖z‖ ≤ 1) (p : ℕ) :
    HasSum (fun n ↦ summand c z q n p) (rate p q c (z^p)) := by
  rcases p with _|p
  · simp only [rate,Nat.cast_zero,mul_zero,zero_mul,Finset.sum_const_zero,zero_div]
    exact hasSum_zero.congr_fun fun n ↦ by simp [summand,cell]
  let f := fun k : ℕ ↦ (p+1)*(k+1)
  have t := Nat.succ_pos p
  have v : Injective f := fun _ _ d ↦ Nat.succ.inj (Nat.eq_of_mul_eq_mul_left t d)
  apply (v.hasSum_iff _).mp
  · have b : ‖z^(p+1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l
    refine (projected h t u b).congr_fun fun k ↦ ?_
    have a : p+1 ∈ ((p+1)*(k+1)).divisors := Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _,(Nat.mul_pos t (Nat.succ_pos k)).ne'⟩
    have d : (p+1)*(k+1)*q/(p+1) = q*(k+1) := by
      rw [mul_assoc,Nat.mul_div_cancel_left _ t,mul_comm]
    simp only [comp_apply,f,summand,cell,ite_eq_left a,d,mul_left_comm q (p+1),← pow_mul]
  intro m d
  rw [summand,cell,ite_eq_right,zero_mul]
  intro e
  obtain ⟨⟨r,rfl⟩,s⟩ := Nat.mem_divisors.mp e
  obtain _|r := r
  · exact s (Nat.mul_zero _)
  exact d ⟨r,rfl⟩

public theorem rotation_series (h : Fast c) (u : 0 < q) (l : ‖z‖ ≤ 1) :
    Summable (fun p ↦ rate p q c (z^p)) ∧
    HasSum (fun n : ℕ ↦ powerTrace (n+1) q c * z^(q*(n+1)))
      (∑' p, rate p q c (z^p)) := by
  have y : Summable (uncurry (summand c z q)) := by
    refine Summable.of_norm_bounded (absolute h u).norm fun i ↦ ?_
    change ‖summand c z q i.1 i.2‖ ≤ ‖cell c q i.1 i.2‖
    rw [summand,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) l)
  have r (n : ℕ) := (cell_sum c q n).mul_right (z^(q*n))
  have a := y.hasSum.prod_fiberwise r
  have d := y.prod_symm.hasSum.prod_fiberwise (fun p ↦ by_period h.repelling u l p)
  have b : ∑' p, rate p q c (z^p) = ∑' i, uncurry (summand c z q) i :=
    d.tsum_eq.trans (Equiv.tsum_eq (Equiv.prodComm _ _) _)
  refine ⟨d.summable,?_⟩
  rw [b]
  simpa only [Finset.sum_range_one,ite_eq_left rfl,ite_true,zero_mul,sub_zero,
    ite_eq_right (Nat.succ_ne_zero _)] using (hasSum_nat_add_iff' 1).mpr a

end TracePair.Chebyshev

end
end MandelbrotArea.Periods.RadialSum
