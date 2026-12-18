module

public import MandelbrotArea.RadialSumLogFirst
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
# Möbius coefficients in the first variation of the inverse multiplier traces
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

public lemma permutes (s : 0 < p) (v : p ∣ n) (h : i ≤ n) (c : ℂ) (f : ℂ → ℂ) :
    ∑ z ∈ exactPoints c p, f ((quad c)^[i] z) = ∑ z ∈ exactPoints c p, f z := by
  have fix (z : ℂ) (u : z ∈ exactPoints c p) : IsPeriodicPt (quad c) p z :=
    (fixed_iff s).mp (exact_fixed u)
  have b (z : ℂ) (u : z ∈ exactPoints c p) (j : ℕ) :
      (quad c)^[j] z ∈ exactPoints c p :=
    (exact_iff s).mpr ((minimalPeriod_apply_iterate ⟨p,s,fix _ u⟩ j).trans ((exact_iff s).mp u))
  refine Finset.sum_bij (fun z _ ↦ (quad c)^[i] z) (fun z u ↦ b z u i) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro z u w y e
    have d := congrArg ((quad c)^[n-i]) e
    rwa [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel h,
      ((fix z u).trans_dvd v).eq,((fix w y).trans_dvd v).eq] at d
  intro z u
  exact ⟨_,b z u (n-i),by rw [← iterate_add_apply,Nat.add_sub_of_le h,
    ((fix z u).trans_dvd v).eq]⟩

public theorem fiber_error {F : ℂ → ℂ → ℂ} (s : 0 < p)
    (h : Tendsto (fun x : Circle p ↦ F (coord x) (origin x)) (punctured p) (𝓝 0)) :
    Tendsto (fun c ↦ ∑ z ∈ exactPoints c p, F c z) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  let δ := ε / (2^p+1)
  have b : 0 < δ := by unfold δ; positivity
  have l := eventually_comap.mp ((Metric.tendsto_nhds.mp h) δ b)
  filter_upwards [l] with c v
  rw [dist_zero_right]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ ∑ _ ∈ exactPoints c p, δ := by
      apply Finset.sum_le_sum
      intro z u
      have w := v ⟨(c,z),u⟩ rfl
      rw [dist_zero_right] at w
      exact w.le
    _ ≤ 2^p * δ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have u : exactPoints c p ⊆ fixed c p := fun _ ↦ exact_fixed
      have f := (Finset.card_le_card u).trans (card_max c s)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast f) b.le
    _ < ε := by
      have w : (2^p+1)*δ = ε := mul_div_cancel₀ ε (by positivity)
      linarith

@[expose] public def err (p k : ℕ) (c z : ℂ) :=
  ((2:ℂ)^(p*k)*(mulAt c z p)⁻¹^k - 1)/c -
    ∑ i ∈ Finset.range (p*k), ((quad c)^[i+1] z)⁻¹

public lemma error_limit (s : 1 < p) (k : ℕ) :
    Tendsto (fun c ↦ ∑ z ∈ exactPoints c p, err p k c z) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  apply fiber_error (by omega : 0 < p)
  refine (first_expansion s (p*k)).congr' ?_
  filter_upwards [(track_ne s 0).filter_mono (punctured_le p)] with x h
  have d : IsPeriodicPt (quad (coord x)) p (origin x) :=
    (fixed_iff (by omega : 0 < p)).mp (exact_fixed x.property)
  have b : track x (p*k) = origin x := (d.trans_dvd (dvd_mul_right _ k)).eq
  have u : origin x ≠ 0 := h
  rw [factor,b,mul_div_cancel_right₀ _ u,weight_pow (show point (coord x) (origin x) p =
      origin x from d),div_eq_mul_inv ((2:ℂ)^(p*k)),← inv_pow]
  rfl

public theorem linear_expansion (s : 1 < p) (k : ℕ) :
    Tendsto (fun c ↦ ((2:ℂ)^(p*k) * exactPower p k c - 2*(count p:ℂ)) / c)
      (𝓝[≠] (0:ℂ)) (𝓝 ((p*k:ℕ) * mu p)) := by
  have a : 0 < p := by omega
  have t := (error_limit s k).add ((inverse_limit s).const_mul ((p*k:ℕ):ℂ))
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_allowed a] with c u
  have h : ∑ z ∈ exactPoints c p, ∑ i ∈ Finset.range (p*k), ((quad c)^[i+1] z)⁻¹ =
      ((p*k:ℕ):ℂ) * ∑ z ∈ exactPoints c p, z⁻¹ := by
    rw [Finset.sum_comm]
    conv_rhs => rw [← Finset.card_range (p*k),← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun i v ↦ permutes a (dvd_mul_right _ _)
      (Finset.mem_range.mp v) c (·⁻¹)
  unfold err
  rw [Finset.sum_sub_distrib,h,sub_add_cancel,← Finset.sum_div,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one,point_card u a,exactPower]
  push_cast
  rfl

end LogMean

end
end MandelbrotArea.Periods.RadialSum
