module

public import MandelbrotArea.RadialSumLogLocal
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
# Divisor traces at small nonzero parameters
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

/-- Regularity is needed only for the divisors of the chosen period. -/
@[expose] public def allowed (p : ℕ) (c : ℂ) := ∀ d, d ∣ p → c ∉ forbidden d

public lemma eventually_allowed (v : 0 < p) :
    ∀ᶠ c in 𝓝[≠] (0:ℂ), allowed p c := by
  filter_upwards [(eventually_all_finset p.divisors).mpr
    (fun _ h ↦ eventually_off (forbidden_finite (divisor_pos h)) 0)] with c b
  exact fun d e ↦ b d (Nat.mem_divisors.mpr ⟨e,v.ne'⟩)

public lemma point_card (h : allowed p c) (t : 0 < p) :
    (exactPoints c p).card = 2 * count p := by
  have q (k : ℕ) (d : k ∣ p) :
      (∑ i ∈ k.divisors, ((exactPoints c i).card:ℤ)) =
      ∑ i ∈ k.divisors, (2:ℤ)*count i := by
    have y := Nat.pos_of_dvd_of_pos d t
    have a := decompose_points (c:=c) y (fun _ ↦ (1:ℤ))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,card_regular y (h k d)] at a
    rw [← a,← Finset.mul_sum,← Nat.cast_sum,TracePair.Means.all_count y]
    have b : 2^k = 2*2^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel y]
    exact_mod_cast b
  exact_mod_cast divisor_unique (F:=fun i ↦ ((exactPoints c i).card:ℤ))
    (G:=fun i ↦ (2:ℤ)*count i) t q (dvd_refl p)

/-- The divisor argument of `Susceptibility.exact_kernel` with local regularity. -/
public theorem regular_kernel (h : allowed p c) (d : p ∣ n+1) :
    exactPower p ((n+1)/p) c =
      ∑ a ∈ exactCenters p, kernel n a (fun z ↦ (c-z)⁻¹) := by
  have a (q : ℕ) (u : q ∣ p) :
      (∑ i ∈ q.divisors, exactPower i ((n+1)/i) c) =
      ∑ i ∈ q.divisors, ∑ a ∈ exactCenters i, kernel n a (fun z ↦ (c-z)⁻¹) := by
    have b := Nat.pos_of_dvd_of_pos (u.trans d) (Nat.succ_pos n)
    have e := Nat.mul_div_cancel' (u.trans d)
    have t := power_formula b (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) (u.trans d)) b)
      e (h q u)
    rw [decompose_power b,e,decompose_centers b] at t
    exact t
  -- Uniqueness here is applied to the divisors of p.
  exact divisor_unique (F:=fun i ↦ exactPower i ((n+1)/i) c)
    (G:=fun i ↦ ∑ a ∈ exactCenters i, kernel n a (fun z ↦ (c-z)⁻¹))
    (Nat.pos_of_dvd_of_pos d (Nat.succ_pos n)) a (dvd_refl p)

public theorem power_limit (t : 1 < p) (k : ℕ) :
    Tendsto (exactPower p k) (𝓝[≠] (0:ℂ)) (𝓝 (2*(count p:ℂ)*(2:ℂ)⁻¹^(p*k))) := by
  have a : 0 < p := by omega
  have h := ((multiplier t).inv₀ (by norm_num)).pow k
  rw [inv_pow,← pow_mul,← inv_pow] at h
  rw [Metric.tendsto_nhds]
  intro ε e
  let δ := ε / (2^p+1)
  have b : 0 < δ := by unfold δ; positivity
  have l := eventually_comap.mp ((Metric.tendsto_nhds.mp h) δ b)
  filter_upwards [eventually_allowed a,l.filter_mono nhdsWithin_le_nhds] with c y v
  have q : 2*(count p:ℂ)*(2:ℂ)⁻¹^(p*k) =
      ∑ _ ∈ exactPoints c p, (2:ℂ)⁻¹^(p*k) := by
    rw [Finset.sum_const,nsmul_eq_mul,point_card y a]
    push_cast
    rfl
  rw [dist_eq_norm,q,exactPower,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ ∑ _ ∈ exactPoints c p, δ := by
      apply Finset.sum_le_sum
      intro z u
      have w := v ⟨(c,z),u⟩ rfl
      rw [dist_eq_norm] at w
      exact w.le
    _ ≤ 2^p * δ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have u : exactPoints c p ⊆ fixed c p := fun _ ↦ exact_fixed
      have f := (Finset.card_le_card u).trans (card_max c a)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast f) b.le
    _ < ε := by
      have w : (2^p+1)*δ = ε := mul_div_cancel₀ ε (by positivity)
      linarith

end LogMean

end
end MandelbrotArea.Periods.RadialSum
