module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Taylor coefficient rules at zero used to extract a rational recurrence. -/

open Asymptotics Filter Finset
open scoped Topology

namespace MandelbrotArea

@[expose] public noncomputable section

def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

variable {f g : ℂ → ℂ} {n k : ℕ}

lemma coeff_congr (h : f =ᶠ[𝓝 0] g) (n : ℕ) : coeff f n = coeff g n := by
  unfold coeff
  rw [h.iteratedDeriv_eq n]

lemma coeff_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z ↦ f z + g z) n = coeff f n + coeff g n := by
  unfold coeff
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

lemma coeff_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z ↦ f z * g z) n =
      ∑ i ∈ range (n + 1), coeff f i * coeff g (n - i) := by
  unfold coeff
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have h : (n.choose i : ℂ) * i.factorial * (n - i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [← div_eq_mul_inv, div_mul_div_comm, div_eq_div_iff]
  · conv_rhs => rw [← h]
    ring
  · exact_mod_cast (Nat.factorial_pos n).ne'
  · exact_mod_cast (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (n - i))).ne'

lemma coeff_shift (hf : AnalyticAt ℂ f 0) (k n : ℕ) :
    coeff (fun z ↦ z ^ k * f z) n = if k ≤ n then coeff f (n - k) else 0 := by
  rw [coeff_mul (by fun_prop) hf]
  have mono (i : ℕ) : coeff (fun z ↦ z ^ k) i = if i = k then 1 else 0 := by
    unfold coeff
    rw [iteratedDeriv_fun_pow_zero]
    split
    · subst i
      exact div_self (by exact_mod_cast (Nat.factorial_pos k).ne')
    · simp
  simp [mono, ite_mul]

/-- If an analytic function is O(z^k), every coefficient below degree k vanishes. -/
lemma coeff_vanish (hf : AnalyticAt ℂ f 0) (h : f =O[𝓝 0] fun z ↦ z ^ k) (hn : n < k) :
    coeff f n = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (coeff f)
  have hp : HasFPowerSeriesAt f p 0 := hf.hasFPowerSeriesAt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have rem := hp.isBigO_sub_partialSum_pow (n + 1)
    have small : f =O[𝓝 0] fun z ↦ ‖z‖ ^ (n + 1) := by
      refine h.trans (IsBigO.of_bound 1 ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      simp only [Metric.mem_ball, dist_zero_right] at hz
      simpa only [norm_pow, norm_norm, one_mul] using
        pow_le_pow_of_le_one (norm_nonneg z) hz.le hn
    have part : p.partialSum (n + 1) = (fun z ↦ p n fun _ ↦ z) := by
      funext z
      refine sum_eq_single_of_mem n (mem_range.mpr n.lt_succ_self) fun i hi hne ↦ ?_
      have ilt := (Nat.le_of_lt_succ (mem_range.mp hi)).lt_of_ne hne
      simp [p, ih i ilt (ilt.trans hn)]
    simp only [part, zero_add] at rem
    have term : (fun z ↦ p n fun _ ↦ z) =O[𝓝 0] fun z ↦ ‖z‖ ^ (n + 1) := by
      simpa only [sub_sub_cancel] using small.sub rem
    simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff, p] using
      term.continuousMultilinearMap_apply_eq_zero 1

end

end MandelbrotArea
