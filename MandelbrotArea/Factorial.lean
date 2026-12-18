module

public import MandelbrotArea.Moments
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite formulas and a reconstruction of the missing constant

Each positive frequency is given by a sum over the divisors of the
frequency. The missing zeroth moment is a strict extremum recovered
along the factorials.
-/

open Filter Set MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

public theorem moment_finite {n : ℕ} (hn : 0 < n) :
    moment n = -2 * ((∑ q ∈ n.divisors, signedArea n q : ℝ) : ℂ) := by
  rw [moment_formula, tsum_eq_sum (s := n.divisors)]
  intro q hq
  simp [signedArea,show ¬ q ∣ n from fun d ↦ hq (Nat.mem_divisors.mpr ⟨d,hn.ne'⟩)]

public theorem moment_one : moment 1 = (3:ℂ)*π/4 := by
  rw [moment_finite one_pos,Nat.divisors_one,Finset.sum_singleton]
  norm_num [signedArea,area,layer_one,Interior.cardioid_area]
  ring

public theorem moment_two : moment 2 = -(5:ℂ)*π/8 := by
  rw [moment_finite (by decide : 0 < 2),Nat.prime_two.divisors]
  norm_num [signedArea,area,layer_one,layer_two,Interior.cardioid_area,Interior.bulb_area]
  ring

public lemma signed_bound (n q : ℕ) : ‖signedArea n q‖ ≤ area q := by
  unfold signedArea
  split
  · split <;> simp [Real.norm_of_nonneg (area_nonneg q)]
  · simpa using area_nonneg q

public lemma signed_summable (n : ℕ) : Summable (signedArea n) :=
  Summable.of_norm_bounded area_sum (signed_bound n)

public theorem moment_strict {n : ℕ} (hn : 0 < n) : (moment 0).re < (moment n).re := by
  have le : signedArea n ≤ area := fun q ↦ (le_abs_self _).trans (signed_bound n q)
  have nd : ¬ n+1 ∣ n := fun h ↦ (Nat.lt_succ_self n).not_ge (Nat.le_of_dvd hn h)
  have lt : signedArea n (n+1) < area (n+1) := by
    simpa [signedArea,nd,area] using layer_pos (q := n+1) (by omega)
  have t := (signed_summable n).tsum_lt_tsum le lt area_sum
  rw [moment_formula,moment_formula]
  simp only [signedArea, dvd_zero, ↓reduceIte] at t ⊢
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, mul_zero, sub_zero]
  linarith

private lemma eventual_sign (q : ℕ) :
    ∀ᶠ j : ℕ in atTop, signedArea j.factorial q = area q := by
  rcases q.eq_zero_or_pos with rfl | hq
  · exact Eventually.of_forall fun n ↦ by simp [signedArea,area,layer_zero]
  filter_upwards [eventually_ge_atTop (2*q)] with n hn
  have d := Nat.dvd_factorial (by omega : 0 < 2*q) hn
  have d' : q ∣ n.factorial := dvd_trans (dvd_mul_left _ _) d
  simp [signedArea,d,d']

public theorem moment_factorial :
    Tendsto (fun j : ℕ ↦ moment j.factorial) atTop (𝓝 (moment 0)) := by
  have t : Tendsto (fun j : ℕ ↦ ∑' q, signedArea j.factorial q)
      atTop (𝓝 (∑' q, area q)) :=
    tendsto_tsum_of_dominated_convergence area_sum
      (fun q ↦ tendsto_const_nhds.congr' ((eventual_sign q).mono fun _ h ↦ h.symm))
      (Eventually.of_forall fun j ↦ signed_bound _)
  simp_rw [moment_formula]
  simp only [signedArea, dvd_zero, ↓reduceIte] at t ⊢
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp t).const_mul _

end
end MandelbrotArea.Periods
