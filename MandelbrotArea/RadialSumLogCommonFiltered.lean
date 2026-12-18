module

public import MandelbrotArea.RadialSumLogCommonPowers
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
# Taylor coefficients with periods restricted to divisors of an earlier return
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

@[expose] public def filtered (n m : ℕ) (c : ℂ) :=
  ∑ p ∈ n.divisors.erase 1, ∑ a ∈ exactCenters p, poleJet m a 0 c

public lemma lift_divisor (h : n ∣ m+1) (u : p ∈ n.divisors.erase 1) :
    p ∈ (m+1).divisors.erase 1 := by
  obtain ⟨v,d⟩ := Finset.mem_erase.mp u
  exact Finset.mem_erase.mpr ⟨v,Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors d).trans h,Nat.succ_ne_zero _⟩⟩

public lemma filtered_analytic (h : n ∣ m+1) :
    AnalyticAt ℂ (filtered n m) 0 :=
  Finset.analyticAt_fun_sum _ fun _ u ↦ parts_analytic (lift_divisor h u)

public lemma together (M : Motion n) (e : n*k = m+1) :
    total M k =ᶠ[𝓝 0] fun c ↦ M.reciprocal 1 c ^ k + filtered n m c := by
  have d : n ∣ m+1 := ⟨k,e.symm⟩
  have a := ((M.reciprocal_analytic 1 (one_phase _ M.pos)).fun_pow k).fun_add
    (filtered_analytic d)
  apply ((analytic M k).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    a.continuousAt).mp
  filter_upwards [decomposition M k,eventually_allowed M.pos] with c v h
  rw [add_comm (M.reciprocal 1 c ^ k),← sub_eq_iff_eq_add,v,filtered,e]
  refine Finset.sum_congr rfl fun p u ↦ ?_
  have t := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp u).2
  have y : allowed p c := fun j l ↦ h j (l.trans t)
  rw [regular_kernel y (t.trans d)]
  simp only [poleJet,pow_zero,one_mul,pole]

public theorem cancel (h : n ∣ m+1) (u : 0 < q) (b : q < n) :
    coeff (filtered n m) q = coeff (combined m) q := by
  obtain ⟨M⟩ := has_motion (show 0 < n by omega)
  obtain ⟨k,e⟩ := h
  obtain ⟨N⟩ := has_motion (Nat.succ_pos m)
  have d : n ∣ m+1 := ⟨k,e⟩
  have l := gap M k u b
  rw [coeff_congr (together M e.symm),coeff_add
    ((M.reciprocal_analytic 1 (one_phase _ M.pos)).fun_pow k) (filtered_analytic d)] at l
  have x {r : ℕ} (y : r = n*k) (L : Motion r) :
      (fun c ↦ M.reciprocal 1 c ^ k) =ᶠ[𝓝 0] L.reciprocal 1 := by
    subst r
    exact fixed_power M L
  rw [coeff_congr (x e N)] at l
  rw [N.positive_coeff u (b.trans_le (Nat.le_of_dvd (Nat.succ_pos m) d))]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans l)

public lemma coefficient (h : n ∣ m+1) (j : ℕ) :
    coeff (filtered n m) (j+1) = (-1:ℂ)^(j+1) * ((m+1:ℂ) *
      ∑ p ∈ n.divisors.erase 1, ∑ U ∈ Collar.block p, Test.channel (Gap.test j) (m+1) U) := by
  unfold filtered
  rw [coeff_fin _ (fun _ t ↦ parts_analytic (lift_divisor h t)),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p t ↦ ?_
  have y := lift_divisor h t
  rw [coeff_fin _ (fun a l ↦ jet_analytic (admissible_index y l).1
    (admissible_index y l).2 0)]
  rw [TracePair.Means.centers_eq,Finset.sum_image Tip.inject_central.injOn,Finset.mul_sum,Finset.mul_sum]
  have b := (Finset.mem_erase.mp y).2
  refine Finset.sum_congr rfl fun U d ↦ ?_
  have l : central U ∈ exactCenters p := by
    rw [TracePair.Means.centers_eq]
    exact Finset.mem_image_of_mem _ d
  rw [coefficient_law (admissible_index y l).1 (admissible_index y l).2]
  exact congrArg ((-1:ℂ)^(j+1) * ·) (channel_eq (Nat.dvd_of_mem_divisors b) (divisor_pos b) d _)

public theorem filtered_channels (h : n ∣ m) (z : 0 < m) (t : j+1 < n) :
    ∑ p ∈ n.divisors.erase 1, ∑ U ∈ Collar.block p, Test.channel (Gap.test j) m U =
      (-1:ℂ)^j * (2:ℂ)⁻¹^m * ((m+2*j+1).choose j:ℂ) / (j+1:ℂ) := by
  rcases m with _|m
  · omega
  have a := cancel h (Nat.succ_pos j) t
  rw [coefficient h,combined_laurent] at a
  rw [← nonfixed_channels (t.trans_le (Nat.le_of_dvd z h))]
  exact mul_left_cancel₀ (show (m+1:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
    (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)) a)

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
