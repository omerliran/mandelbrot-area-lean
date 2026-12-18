module

public import MandelbrotArea.RadialSumLogCommonInverse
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
# A common exponential estimate for multiplier traces from each finite cycle family
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

variable (M : Motion n)

public theorem local_disk :
    ∃ r : ℝ, 0 < r ∧ ∀ c ∈ closedBall (0:ℂ) r, ∀ z ∈ phases n,
      AnalyticAt ℂ (M.reciprocal z) c ∧ ‖M.reciprocal z c‖ < (3/4:ℝ)^n := by
  have a : ∀ᶠ c in 𝓝 0, ∀ z ∈ phases n,
      AnalyticAt ℂ (M.reciprocal z) c ∧ ‖M.reciprocal z c‖ < (3/4:ℝ)^n := by
    refine (Finset.eventually_all _).mpr fun z h ↦ ?_
    have y := M.reciprocal_analytic z h
    apply y.eventually_analyticAt.and
    apply y.continuousAt.norm.eventually (gt_mem_nhds _)
    change ‖M.reciprocal z 0‖ < (3/4:ℝ)^n
    rw [Motion.reciprocal,M.initial z h,(phase_point M.pos h).2,norm_inv,norm_pow,
      Complex.norm_ofNat,← inv_pow]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) M.pos.ne'
  exact nhds_basis_closedBall.eventually_iff.mp a

public theorem cycle_bound (q : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ phases n, ∀ k : ℕ,
      ‖coeff (fun c ↦ M.reciprocal z c ^ k) q‖ ≤ B * (3/4:ℝ)^(n*k) := by
  obtain ⟨r,t,a⟩ := local_disk M
  refine ⟨1/r^q,by positivity,fun z u k ↦ ?_⟩
  have d : AnalyticOnNhd ℂ (fun c ↦ M.reciprocal z c ^ k) (closedBall 0 r) :=
    fun w h ↦ ((a w h z u).1).fun_pow k
  have y := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q t
    (d.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
    (C:=(3/4:ℝ)^(n*k)) (fun w h ↦ by
      rw [norm_pow,pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (a w (sphere_subset_closedBall h) z u).2.le _)
  rw [coeff,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Nat.factorial_pos q)]
  exact y.trans_eq (by ring)

include M in
public lemma family_bound (q : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m k, n*k = m+1 →
      ‖coeff (filtered n m) q‖ ≤ B * (3/4:ℝ)^(m+1) := by
  obtain ⟨B,t,h⟩ := cycle_bound M q
  refine ⟨(phases n).card * B + B,by positivity,fun m k e ↦ ?_⟩
  have l := together M e
  have d : n ∣ m+1 := ⟨k,e.symm⟩
  have b := coeff_congr l q
  rw [coeff_add ((M.reciprocal_analytic 1 (one_phase _ M.pos)).fun_pow _)
    (filtered_analytic d)] at b
  rw [eq_sub_of_add_eq' b.symm,← e,add_mul,mul_assoc]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (h 1 (one_phase _ M.pos) k))
  unfold total
  rw [coeff_fin _ (fun z t ↦ (M.reciprocal_analytic z t).fun_pow _)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun z h' ↦ h z h' k)).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul]))

public theorem bound (u : 0 < q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n m, n ∣ m+1 →
      ‖coeff (filtered n m) q‖ ≤ B * (3/4:ℝ)^(m+1) := by
  have a (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ m, n ∣ m+1 →
      ‖coeff (filtered n m) q‖ ≤ B * (3/4:ℝ)^(m+1) := by
    by_cases h : 0 < n
    · obtain ⟨L⟩ := has_motion h
      obtain ⟨B,d,e⟩ := family_bound L q
      exact ⟨B,d,fun m ⟨k,t⟩ ↦ e m k t.symm⟩
    exact ⟨0,le_rfl,fun m l ↦ (h (Nat.pos_of_dvd_of_pos l (Nat.succ_pos _))).elim⟩
  choose B t b using a
  obtain ⟨L⟩ := has_motion one_pos
  obtain ⟨D,h,y⟩ := cycle_bound L q
  have s : 0 ≤ ∑ i ∈ Finset.range (q+1), B i := Finset.sum_nonneg fun _ _ ↦ t _
  refine ⟨D + ∑ i ∈ Finset.range (q+1), B i,by positivity,fun n m d ↦ ?_⟩
  by_cases v : n ≤ q
  · refine (b n m d).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (Finset.single_le_sum (f:=B) (fun _ _ ↦ t _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le v))).trans (le_add_of_nonneg_left h)
  obtain ⟨N⟩ := has_motion (Nat.succ_pos m)
  have r : (fun c ↦ L.reciprocal 1 c ^ (m+1)) =ᶠ[𝓝 0] N.reciprocal 1 := by
    have f {p n : ℕ} (e : n = 1*p) (R : Motion n) :
        (fun c ↦ L.reciprocal 1 c ^ p) =ᶠ[𝓝 0] R.reciprocal 1 := by subst n; exact fixed_power L R
    exact f (one_mul _).symm N
  rw [cancel d u (lt_of_not_ge v),N.positive_coeff u
    ((lt_of_not_ge v).trans_le (Nat.le_of_dvd (Nat.succ_pos m) d)),norm_neg,← coeff_congr r]
  have g := y 1 (one_phase _ L.pos) (m+1)
  rw [one_mul] at g
  exact g.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right s) (by positivity))

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
