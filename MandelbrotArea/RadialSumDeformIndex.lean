module

public import MandelbrotArea.RadialSumDeformEdgeRate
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
# A fixed-point index identity at every order of the chart power traces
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
open Means (chartPower)

public theorem integrate_series {ι : Type*} {F : ι → ℂ → ℂ} {u : ι → ℝ}
    (h : Summable u) (c : ∀ i, ContinuousOn (F i) (Metric.sphere 0 1))
    (g : ContinuousOn f (Metric.sphere 0 1))
    (e : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i ↦ F i z) (f z))
    (b : ∀ i z, ‖z‖ = 1 → ‖F i z‖ ≤ u i) :
    HasSum (fun i ↦ circleAverage (F i) 0 1) (circleAverage f 0 1) := by
  have y := (tendstoUniformlyOn_tsum (f:=F) h (s:=Metric.sphere (0:ℂ) 1)
    (fun i z l ↦ b i z (mem_sphere_zero_iff_norm.mp l))).congr_right
      (g:=f) (fun z l ↦ (e z (mem_sphere_zero_iff_norm.mp l)).tsum_eq)
  change Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, circleAverage (F i) 0 1) atTop
    (𝓝 (circleAverage f 0 1))
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp y (ε/2) (half_pos p)] with s v
  have A := continuousOn_finsetSum s (f:=F) (fun i _ ↦ c i)
  rw [dist_comm,dist_eq_norm,← Real.circleAverage_fun_sum
    (fun i _ ↦ (c i).circleIntegrable zero_le_one),
    ← Real.circleAverage_fun_sub (g.circleIntegrable zero_le_one)
      (A.circleIntegrable zero_le_one)]
  refine lt_of_le_of_lt (Real.norm_circleAverage_le_circleAverage_norm.trans
    (Real.circleAverage_mono_on_of_le_circle ?_ ?_)) (half_lt_self p)
  · exact (g.sub A).norm.circleIntegrable zero_le_one
  intro z l
  rw [abs_one] at l
  simpa only [dist_eq_norm] using (v z l).le


public lemma six (y : ‖z‖ = 1) : ‖(6:ℂ)*z‖ = 2*(2+1) := by
  rw [norm_mul,y]
  norm_num

@[expose] public def traceTerm (q j k : ℕ) (z : ℂ) :=
  (6*z)^(j+1) * powerTrace q (k+1) (6*z)

public lemma index_sum (t : 0 < q) (j : ℕ) (h : ‖z‖ = 1) :
    HasSum (fun k ↦ traceTerm q j k z) 0 := by
  have b := Exterior.repelling (by norm_num : (1:ℝ)<2) (six h)
  have v (w : ℂ) (e : w ∈ fixed (6*z) q) : HasSum
      (fun k : ℕ ↦ (mulAt (6*z) w q)⁻¹^(k+1))
      (mulAt (6*z) w q - 1)⁻¹ := by
    have i := Exterior.geometric (norm_one.trans_lt (repels b t e))
    simpa only [one_pow,mul_one] using i
  have i := (hasSum_sum v).mul_left ((6*z)^(j+1))
  rw [index_formula b t,mul_zero] at i
  exact i

public lemma trace_bound (t : 0 < q) (j k : ℕ) (h : ‖z‖ = 1) :
    ‖traceTerm q j k z‖ ≤ (6^(j+1)*(2:ℝ)^q) * (((2*2:ℝ)^q)⁻¹^(k+1)) := by
  rw [traceTerm,norm_mul,norm_pow,six h,show (2:ℝ)*(2+1)=6 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Exterior.powers (by norm_num) (six h) t (k+1)) (by positivity)

@[expose] public def pointTerm (p j k : ℕ) (z : ℂ) :=
  (6*z)^(j+1) * Means.mixed (p*k-1) p 0 (6*z)

public lemma point_cont (p j k : ℕ) : ContinuousOn (pointTerm p j k) (Metric.sphere 0 1) := by
  have a := Exterior.mixed_cont (show (2:ℝ)<6 by norm_num) (p*k-1) p 0
  rw [Complex.ofReal_ofNat] at a
  exact (show Continuous (fun z : ℂ ↦ (6*z)^(j+1)) by fun_prop).continuousOn.mul a

public lemma point_mean (p j k : ℕ) :
    circleAverage (pointTerm p j k) 0 1 = Means.row (p*k-1) p j := by
  have y := Exterior.coefficient (show (2:ℝ)<6 by norm_num) (p*k-1) p 0 j
  rw [Complex.ofReal_ofNat,Nat.zero_add] at y
  exact y

public lemma trace_eq (t : 0 < q) (j k : ℕ) (h : ‖z‖ = 1) :
    traceTerm q j k z = ∑ p ∈ q.divisors, pointTerm p j (q*(k+1)/p) z := by
  rw [traceTerm,decompose_power t,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p e ↦ ?_
  have d := dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors e) (k+1)
  have u := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos t (Nat.succ_pos _)) d) (divisor_pos e)
  rw [pointTerm,Exterior.identification (by norm_num) (six h) (divisor_pos e) u]

public lemma trace_cont (t : 0 < q) (j k : ℕ) :
    ContinuousOn (traceTerm q j k) (Metric.sphere 0 1) :=
  (continuousOn_finsetSum q.divisors (f:=fun p ↦ pointTerm p j (q*(k+1)/p))
    (fun _ _ ↦ point_cont _ _ _)).congr fun _ e ↦ trace_eq t _ _ (mem_sphere_zero_iff_norm.mp e)

@[expose] public def complete (q k m : ℕ) :=
  ∑ p ∈ q.divisors, chartPower p (q*k/p) m

public lemma trace_mean (t : 0 < q) (j k : ℕ) :
    (j+1:ℂ) * circleAverage (traceTerm q j k) 0 1 =
      (q:ℂ) * ((k+1:ℂ) * complete q (k+1) (j+1)) := by
  rw [Real.circleAverage_congr_sphere (f₂:=fun z ↦
    ∑ p ∈ q.divisors, pointTerm p j (q*(k+1)/p) z)
    (fun _ e ↦ trace_eq t _ _ (by simpa using e)),
    Real.circleAverage_fun_sum (fun _ _ ↦ (point_cont _ _ _).circleIntegrable zero_le_one),
    complete,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p e ↦ ?_
  have d := dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors e) (k+1)
  have u := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos t (Nat.succ_pos _)) d) (divisor_pos e)
  rw [point_mean,Means.row_eq (divisor_pos e) u,← Nat.cast_mul,Nat.mul_div_cancel' d,Nat.cast_mul,
    Nat.cast_succ,mul_assoc]

public theorem index_moments (t : 0 < q) (j : ℕ) :
    HasSum (fun k : ℕ ↦ (k+1:ℂ)*complete q (k+1) (j+1)) 0 := by
  have u : ((2*2:ℝ)^q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) t.ne')
  have y := (summable_geometric_of_lt_one (by positivity) u)
  have b := ((summable_nat_add_iff 1).mpr y).mul_left (6^(j+1)*(2:ℝ)^q)
  have l := integrate_series b (trace_cont t j) (f:=fun _ ↦ 0) continuousOn_const
    (fun _ h ↦ index_sum t j h) (fun _ _ h ↦ trace_bound t j _ h)
  rw [Real.circleAverage_const] at l
  have e := (l.mul_left (j+1:ℂ)).div_const (q:ℂ)
  rw [mul_zero,zero_div] at e
  refine e.congr_fun fun k ↦ ?_
  rw [trace_mean t,mul_div_cancel_left₀ _ (by exact_mod_cast t.ne')]

public theorem first_two (t : 0 < q) (b : 2*(j+1) < q*3) :
    complete q 1 (j+1) + 2*complete q 2 (j+1) = 0 := by
  have y := index_moments t j
  have h : HasSum (fun k : ℕ ↦ (k+1:ℂ)*complete q (k+1) (j+1))
      (∑ k ∈ Finset.range 2, (k+1:ℂ)*complete q (k+1) (j+1)) := by
    refine hasSum_sum_of_ne_finset_zero fun k e ↦ ?_
    have v : 3 ≤ k+1 := by rw [Finset.mem_range] at e; omega
    rw [complete,Finset.sum_eq_zero,mul_zero]
    intro p l
    have d := dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors l) (k+1)
    have u := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos t (Nat.succ_pos _)) d) (divisor_pos l)
    refine Means.above (divisor_pos l) u (Nat.succ_pos _) ?_
    rw [Nat.mul_div_cancel' d]
    exact b.trans_le (Nat.mul_le_mul_left q v)
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,
    one_mul,one_add_one_eq_two] using h.unique y

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
