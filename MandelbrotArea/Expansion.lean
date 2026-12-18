module

public import MandelbrotArea.Density
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dynamical and parameter derivatives along the critical orbit

An exponential lower bound for the dynamical derivative at a thick
parameter forces the series of inverse derivatives to sum to zero.
A nonvanishing result for this series is kept as a separate hypothesis.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- Derivative of the n-th iterate in the dynamical variable at c. -/
@[expose] public def dyn (c : ℂ) (n : ℕ) := (orbit c c n).2

public lemma dyn_succ (c : ℂ) (n : ℕ) :
    dyn c (n+1) = 2 * critical n c * dyn c n := by
  simp only [dyn, orbit, (state c c n).1, critical_eq]

public lemma param_succ (c : ℂ) (n : ℕ) :
    deriv (critical (n+1)) c = 2 * critical n c * deriv (critical n) c + 1 := by
  have h := (((critical_entire n c).hasDerivAt.pow 2).add (hasDerivAt_id' c)).deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  exact h

/-- Finite transversality identity. The term at index zero is 1. -/
public theorem derivative_ratio {c : ℂ} (h : ∀ n, dyn c n ≠ 0) (n : ℕ) :
    deriv (critical n) c / dyn c n = ∑ j ∈ Finset.range (n+1), (dyn c j)⁻¹ := by
  induction n with
  | zero => simp [critical, dyn, orbit]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, param_succ, add_div, one_div]
    congr 1
    rw [div_eq_div_iff (h _) (h _), dyn_succ]
    ring

/-- If the inverse-derivative series has a nonzero sum, subexponential
growth in parameter space transfers to the dynamical derivative. -/
public theorem slow_dynamical {c s : ℂ} (slow : Subexponential c)
    (h : ∀ n, dyn c n ≠ 0) (sum : HasSum (fun j ↦ (dyn c j)⁻¹) s) (hs : s ≠ 0)
    {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n ↦ ‖dyn c n‖ / b^n) atTop (𝓝 0) := by
  have p := slow 1 b hb
  simp only [iteratedDeriv_one] at p
  have r := sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, ← derivative_ratio h] at r
  have u := p.div r.norm (norm_ne_zero_iff.mpr hs)
  rw [zero_div] at u
  refine u.congr' ?_
  filter_upwards [r.eventually_ne hs] with n hn
  have hp := (div_ne_zero_iff.mp hn).1
  simp only [Pi.div_apply, norm_div]
  have hn' := norm_ne_zero_iff.mpr hp
  have hd := norm_ne_zero_iff.mpr (h n)
  field_simp

/-- Eventual exponential expansion along the critical orbit. -/
@[expose] public def Expanding (c : ℂ) : Prop :=
  ∃ b : ℝ, 1 < b ∧ ∀ᶠ n in atTop, b^n ≤ ‖dyn c n‖

public lemma expanding_data {c : ℂ} (hc : Expanding c) :
    (∀ n, dyn c n ≠ 0) ∧ Summable (fun j ↦ ‖(dyn c j)⁻¹‖) := by
  obtain ⟨b,hb,grow⟩ := hc
  have hb0 := zero_lt_one.trans hb
  constructor
  · intro m hm
    obtain ⟨n, hn, low⟩ := ((eventually_ge_atTop m).and grow).exists
    have h : dyn c n = 0 := by
      clear low
      induction n, hn using Nat.le_induction with
      | base => exact hm
      | succ n _ ih => rw [dyn_succ, ih, mul_zero]
    rw [h, norm_zero] at low
    exact (pow_pos hb0 n).not_ge low
  · refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (inv_nonneg.mpr hb0.le) (inv_lt_one_of_one_lt₀ hb)) ?_
    filter_upwards [grow] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_inv, inv_pow]
    exact inv_anti₀ (pow_pos hb0 n) hn

/-- Unconditional necessary cancellation at any expanding parameter
with subexponential growth of parameter derivatives. -/
public theorem cancellation {c : ℂ} (slow : Subexponential c) (hc : Expanding c) :
    HasSum (fun j ↦ (dyn c j)⁻¹) 0 := by
  obtain ⟨nz, habs⟩ := expanding_data hc
  have h := habs.of_norm.hasSum
  by_cases e : (∑' j, (dyn c j)⁻¹) = 0
  · rwa [e] at h
  obtain ⟨b, hb, grow⟩ := hc
  have lim := slow_dynamical slow nz h e hb
  obtain ⟨n, h₁, h₂⟩ := (grow.and (lim.eventually_lt_const zero_lt_one)).exists
  exact False.elim (h₁.not_gt ((div_lt_iff₀ (pow_pos (zero_lt_one.trans hb) n)).mp h₂
    |>.trans_eq (one_mul _)))

/-- Conditional application. The nonvanishing premise is explicit. -/
public theorem ae_no_expansion_of_nonvanishing
    (nonvanish : ∀ c : ℂ, c ∈ M → (∀ n, dyn c n ≠ 0) →
      Summable (fun n ↦ ‖(dyn c n)⁻¹‖) → (∑' n, (dyn c n)⁻¹) ≠ 0) :
    ∀ᵐ c ∂volume.restrict exceptional, ¬ Expanding c := by
  filter_upwards [ae_restrict_mem exceptional_measurable,
    slow_ae exceptional sdiff_subset exceptional_measurable] with c hc slow grow
  obtain ⟨h, s⟩ := expanding_data grow
  exact nonvanish c hc.1 h s (cancellation slow grow).tsum_eq

end
end MandelbrotArea.Periods
