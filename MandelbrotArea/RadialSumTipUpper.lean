module

public import MandelbrotArea.RadialSumTipMean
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
# A contraction of the full chart coefficients with all periods retained
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Tip

open RadialSum.Affine Spectrum Susceptibility

public lemma translated (h : c ∈ M) : ‖c+2‖ ≤ 3 := by
  have t : ‖c+1‖ ≤ 2 := by
    by_cases d : 1 ≤ ‖c‖
    · have e : ‖c^2+c‖ ≤ 2 := critical_bound h 1
      rw [show c^2+c=c*(c+1) by ring,norm_mul] at e
      exact (le_mul_of_one_le_left (norm_nonneg _) d).trans e
    exact (norm_add_le c 1).trans (by rw [norm_one]; linarith)
  rw [show c+2=c+1+1 by ring]
  exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)

public lemma ambient (U : ↑components) (d : ‖w‖ = 1) : extended U w ∈ M := by
  have b : w ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr d.le
  have i : extended U w ∈ closure M :=
    mem_closure_iff_frequently.mpr ((at_circle U d.le).continuousAt.tendsto.frequently
      ((mem_closure_iff_frequently.mp b).mono (fun _ h ↦ component_sub U
        (Spectrum.inside U (mem_ball_zero_iff.mp h)))))
  have t : IsClosed M := M_eq_multibrot ▸ isCompact_multibrot.isClosed
  rwa [t.closure_eq] at i

@[expose] public def weight (n : ℕ) (U : ↑components) (z : ℂ) :=
  (extended U z)^n * (extended U z + 2)

public theorem weight_bound (n j : ℕ) (U : ↑components) :
    ‖coeff (weight n U) j‖ ≤ 2^n * 3 := by
  have h : AnalyticOnNhd ℂ (weight n U) (closedBall 0 1) := by
    intro z hz
    have b := at_circle U (mem_closedBall_zero_iff.mp hz)
    exact (b.fun_pow _).fun_mul (b.fun_add analyticAt_const)
  have v : DiffContOnCl ℂ (weight n U) (ball 0 1) :=
    (h.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have e (w : ℂ) (t : w ∈ Metric.sphere (0:ℂ) 1) : ‖weight n U w‖ ≤ 2^n * 3 := by
    have d := mem_sphere_zero_iff_norm.mp t
    rw [weight,norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (Spectrum.disk_bound U d) _)
      (translated (ambient U d)) (norm_nonneg _) (by positivity)
  have b := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j zero_lt_one v e
  rw [coeff,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j)]
  exact b.trans_eq (by ring)

public lemma coefficient_row (U : ↑components) (k : ℕ) :
    π * ∑ i ∈ Finset.range k, ‖coeff (deriv (extended U)) i‖^2 ≤
      k * volume.real U.val := by
  have d := (hasSum_nat_add_iff' 1).mpr (Collar.area_sum U)
  rw [Finset.sum_range_one,show centerTerm (central U) 0 = 0 by simp [centerTerm],sub_zero] at d
  have h := d.summable.sum_le_tsum (Finset.range k)
    (fun i _ ↦ by unfold centerTerm; positivity)
  rw [d.tsum_eq] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i t
  have u : (i+1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp t)
  change π * ‖modes U i‖^2 ≤ _
  rw [modes_term]
  refine le_trans (le_of_eq (show π * ‖modes U i‖^2 =
      (i+1:ℝ)*(π * ‖modes U i‖^2/(i+1:ℝ)) by field_simp)) ?_
  exact mul_le_mul_of_nonneg_right u (by positivity)

public theorem probe_bound (n i : ℕ) (U : ↑components) :
    π * ‖coeff (probe n (extended U)) i‖ ^ 2 ≤
      ((i+1:ℝ) * (2^n * 3))^2 * volume.real U.val := by
  let g := deriv (extended U)
  let h := weight n U
  have a : AnalyticAt ℂ g 0 := (germ U).deriv
  have b : AnalyticAt ℂ h 0 :=
    ((germ U).fun_pow _).fun_mul ((germ U).fun_add analyticAt_const)
  let s := Finset.range (i+1)
  have e : probe n (extended U) = fun z ↦ g z * h z :=
    funext fun z ↦ by rw [probe,mul_comm]; rfl
  rw [e,coeff_mul a b]
  have c := Finset.sum_mul_sq_le_sq_mul_sq s (fun j ↦ ‖coeff g j‖)
    (fun j ↦ ‖coeff h (i-j)‖)
  have d : (∑ j ∈ s, ‖coeff h (i-j)‖^2) ≤ (i+1:ℝ)*(2^n*3)^2 := by
    calc
      _ ≤ ∑ _j ∈ s, (2^n*3:ℝ)^2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (weight_bound n (i-j) U) _
      _ = _ := by simp [s]
  have t := norm_sum_le s (fun j ↦ coeff g j * coeff h (i-j))
  simp only [norm_mul] at t
  refine le_trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) t 2).trans c) Real.pi_pos.le) ?_
  rw [← mul_assoc]
  have u := coefficient_row U (i+1)
  rw [Nat.cast_add,Nat.cast_one] at u
  exact (mul_le_mul u d (by positivity) (by positivity)).trans_eq (by ring)

@[expose] public def rate (n : ℕ) := (9/16:ℝ)*(1/4)^n

public theorem rate_total : HasSum rate (3/4) := by
  rw [show (3:ℝ)/4=(9/16)*(1-1/4)⁻¹ by norm_num]
  exact
    (hasSum_geometric_of_norm_lt_one (show ‖(1/4:ℝ)‖ < 1 by norm_num)).mul_left (9/16)

public theorem channel_bound (h : U ∈ families (n+3)) :
    π * ‖channel n U‖ ^ 2 ≤ rate n * volume.real U.val := by
  have p : 0 < n+3 := by omega
  have t := (families_iff p).mp h
  have y := Nat.div_pos (Nat.le_of_dvd p t) (period_pos U)
  let i := (n+3)/period U-1
  have v : (period U:ℝ)*(i+1:ℝ) = n+3 := by
    exact_mod_cast (show period U*(i+1) = n+3 by
      rw [show i+1=(n+3)/period U by unfold i; omega,Nat.mul_div_cancel' t])
  have j : ‖(n:ℂ)+3‖ = n+3 := by simpa using Complex.norm_natCast (n+3)
  rw [channel,norm_div,norm_mul,norm_mul,Complex.norm_natCast,j,norm_pow,
    show ‖(4:ℂ)‖ = 4 by norm_num]
  have a := probe_bound n i U
  calc
    _ = ((period U:ℝ)/((n+3)*4^(n+1)))^2 *
        (π * ‖coeff (probe n (extended U)) i‖ ^ 2) := by unfold i; ring
    _ ≤ ((period U:ℝ)/((n+3)*4^(n+1)))^2 *
        (((i+1:ℝ) * (2^n * 3))^2 * volume.real U.val) :=
      mul_le_mul_of_nonneg_left a (sq_nonneg _)
    _ = rate n * volume.real U.val := by
      rw [← mul_assoc,← mul_pow,div_mul_eq_mul_div,← mul_assoc,v,rate,
        one_div,inv_pow,show (4:ℝ)^n=(2^n)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num,
        pow_succ (4:ℝ) n,show (4:ℝ)^n=(2^n)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
      field_simp
      ring

end Tip

end
end MandelbrotArea.Periods.RadialSum
