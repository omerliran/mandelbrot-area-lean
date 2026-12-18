module

public import MandelbrotArea.RadialSumUniform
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

/-!
# Subsequence limits of a single polynomial statistic
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

@[expose] public def selected (m p : ℕ) := if p ∣ m then area p else 0

public lemma selected_bound (m p : ℕ) : ‖selected m p‖ ≤ area p := by
  rw [selected]
  split
  · exact le_of_eq (Real.norm_of_nonneg (area_nonneg p))
  · rw [norm_zero]; exact area_nonneg _

public lemma selected_eq (h : 0 < m) :
    (∑' p, selected m p) = volume.real (test m) := by
  rw [divisor_transform]
  simp only [selected,area,h,true_and]

@[expose] public def result (a : ℕ) :=
  if a = 0 then volume.real attracting else volume.real (test a)

public lemma selected_total (a : ℕ) : (∑' p, selected a p) = result a := by
  rcases a.eq_zero_or_pos with rfl|h
  · simp only [selected,dvd_zero,ite_true,result,attracting,area,Grid.sum_area]
  · rw [result,ite_eq_right h.ne']
    exact selected_eq h

variable {S : ℕ → ℕ} {a : ℕ}

/-- Only the eventual divisibility pattern enters this limit. -/
public theorem profile (u : Tendsto S atTop atTop)
    (l : ∀ p, 0 < p → ∀ᶠ i in atTop, p ∣ S i ↔ p ∣ a) :
    Tendsto (fun i ↦ difference (S i)) atTop (𝓝 ((2 * Real.log 16 / π) * result a)) := by
  have t : Tendsto (fun i ↦ ∑' p, selected (S i) p) atTop (𝓝 (∑' p, selected a p)) := by
    refine tendsto_tsum_of_dominated_convergence area_sum (fun p ↦ ?_)
      (Eventually.of_forall fun i p ↦ selected_bound (S i) p)
    rcases p.eq_zero_or_pos with rfl|h
    · simp [selected,area,layer_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [l p h] with i v
    simp only [selected,v]
  rw [selected_total] at t
  have g : Tendsto (fun i ↦ volume.real (test (S i))) atTop (𝓝 (result a)) := by
    apply t.congr'
    filter_upwards [u.eventually (eventually_gt_atTop 0)] with i e
    exact selected_eq e
  have d := (compare_squares.comp u).add (g.const_mul (2 * Real.log 16 / π))
  rw [zero_add] at d
  exact d.congr fun _ ↦ sub_add_cancel _ _

public theorem factorial :
    Tendsto (fun i : ℕ ↦ difference i.factorial) atTop
      (𝓝 ((2 * Real.log 16 / π) * volume.real attracting)) := by
  have h : Tendsto Nat.factorial atTop atTop :=
    tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  have t (p : ℕ) (v : 0 < p) : ∀ᶠ i : ℕ in atTop, p ∣ i.factorial ↔ p ∣ 0 := by
    filter_upwards [eventually_ge_atTop p] with i l
    exact iff_of_true (Nat.dvd_factorial v l) (dvd_zero _)
  simpa only [result,ite_true] using profile h t

public theorem prime_track (b : 0 < a) (u : Tendsto S atTop atTop)
    (h : ∀ i, (S i).Prime) :
    Tendsto (fun i ↦ difference (S i * a)) atTop
      (𝓝 ((2 * Real.log 16 / π) * volume.real (test a))) := by
  have t : Tendsto (fun i ↦ S i * a) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_right _ b) u
  have v (p : ℕ) (l : 0 < p) : ∀ᶠ i : ℕ in atTop, p ∣ S i * a ↔ p ∣ a := by
    filter_upwards [u.eventually (eventually_gt_atTop p)] with i e
    have n : ¬ S i ∣ p := fun d ↦ e.not_ge (Nat.le_of_dvd l d)
    exact ⟨((h i).coprime_iff_not_dvd.mpr n).symm.dvd_of_dvd_mul_left,
      fun d ↦ dvd_mul_of_dvd_right d _⟩
  rw [show volume.real (test a) = result a by rw [result,ite_eq_right b.ne']]
  exact profile t v

public theorem normalized :
    Tendsto (fun i : ℕ ↦ (π / (2 * Real.log 16)) * difference i.factorial)
      atTop (𝓝 (volume.real attracting)) := by
  have t := factorial.const_mul (π / (2 * Real.log 16))
  have e : 0 < Real.log 16 := Real.log_pos (by norm_num)
  rw [← mul_assoc,div_mul_div_cancel₀ (show 2 * Real.log 16 ≠ 0 by positivity),div_self Real.pi_pos.ne',one_mul] at t
  exact t

/-- The unweighted sum from the second moments of the distinct zeros of two integer
polynomials. Only the orbit and multiplier recursions and a resultant enter each term. -/
public theorem unweighted :
    Tendsto (fun i : ℕ ↦ ((-(π / Real.log 16) * difference i.factorial : ℝ):ℂ)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  have y := moment_zero
  simp only [moment,pow_zero,one_mul] at y
  rw [y]
  have v := normalized.const_mul (-2:ℝ)
  have t : Tendsto (fun i : ℕ ↦ -(π / Real.log 16) * difference i.factorial)
      atTop (𝓝 (-2 * volume.real attracting)) := by
    exact v.congr fun i ↦ by ring
  rw [show -2 * (volume.real attracting:ℂ) = (↑(-2 * volume.real attracting):ℂ) by push_cast; rfl]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp t

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
