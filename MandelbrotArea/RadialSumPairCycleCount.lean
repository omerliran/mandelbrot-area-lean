module

public import MandelbrotArea.RadialSumPairInfinity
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
# Exact counts and the leading powers of the dynamical trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

public theorem centers_eq (p : ℕ) :
    exactCenters p = (Collar.block p).image central := by
  ext a
  rw [exactCenter_iff,Finset.mem_image]
  constructor
  · intro h
    exact ⟨componentOf a,Collar.mem_block.mpr (by rwa [← Tip.length_eq,center_identity]),
      center_identity a⟩
  rintro ⟨U,l,rfl⟩
  rw [Tip.length_eq]
  exact Collar.mem_block.mp l

public theorem center_card (p : ℕ) :
    (exactCenters p).card = Arithmetic.count p := by
  rw [centers_eq,Finset.card_image_of_injective _ Tip.inject_central,Arithmetic.count_eq,
    Fintype.card_coe]

public theorem all_count (t : 0 < p) :
    ∑ d ∈ p.divisors, Arithmetic.count d = 2^(p-1) := by
  have h := decompose_centers t (fun _ ↦ (1:ℕ))
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Recovery.roots_card,center_card,Nat.cast_id] using h.symm

public theorem point_card (s : Repelling c) (t : 0 < p) :
    (exactPoints c p).card = 2*Arithmetic.count p := by
  have h (k : ℕ) (d : k ∣ p) :
      (∑ i ∈ k.divisors, ((exactPoints c i).card:ℤ)) =
      ∑ i ∈ k.divisors, (2:ℤ)*Arithmetic.count i := by
    have y := Nat.pos_of_dvd_of_pos d t
    have a := decompose_points (c:=c) y (fun _ ↦ (1:ℤ))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,card_regular y (permitted s y)] at a
    rw [← a,← Finset.mul_sum,← Nat.cast_sum,all_count y]
    have b : 2^k = 2*2^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel y]
    exact_mod_cast b
  exact_mod_cast divisor_unique (F:=fun i ↦ ((exactPoints c i).card:ℤ))
    (G:=fun i ↦ (2:ℤ)*Arithmetic.count i) t h (dvd_refl p)

public theorem exact_limit (t : 0 < p) {x : ℂ}
    (h : Tendsto (scaled m k) (horizon p) (𝓝 x)) :
    Tendsto (fun c ↦ c ^ m * exactPower p k c) (cobounded ℂ)
      (𝓝 (2 * (Arithmetic.count p:ℂ) * x)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  let δ := ε / (2^p+1)
  have d : 0 < δ := by unfold δ; positivity
  have l := eventually_comap.mp ((Metric.tendsto_nhds.mp h) δ d)
  filter_upwards [l,tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 6)]
    with c v b
  have a : 2 * (Arithmetic.count p:ℂ) * x = ∑ _ ∈ exactPoints c p, x := by
    rw [Finset.sum_const,nsmul_eq_mul,point_card (large_repels b) t]
    push_cast
    rfl
  rw [dist_eq_norm,a,exactPower,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ ∑ _ ∈ exactPoints c p, δ := by
      apply Finset.sum_le_sum
      intro z u
      have w := v ⟨(c,z),exact_fixed u⟩ rfl
      rw [dist_eq_norm] at w
      exact w.le
    _ ≤ 2^p * δ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have u : exactPoints c p ⊆ fixed c p := fun _ ↦ exact_fixed
      have f := (Finset.card_le_card u).trans (card_max c t)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast f) d.le
    _ < ε := by
      have w : (2^p+1)*δ = ε := mul_div_cancel₀ ε (by positivity)
      linarith

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
