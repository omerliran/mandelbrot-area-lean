module

public import MandelbrotArea.Eliminate
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The neutral-cycle locus has planar area zero

For any specified period and fixed multiplier modulus in (0,1], apply
the double resultant to c and its conjugate. At zero its nonvanishing
follows from the multipliers of z ↦ z². Restricting to lines and using
Fubini then eliminates the entire locus, including irrational rotations.
-/

open Set Metric Filter MeasureTheory Polynomial
open scoped ComplexConjugate Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- Periodic points with multiplier modulus r. Only positive periods
are included in the union below. -/
@[expose] public def level (q : ℕ) (r : ℝ) :=
  {c : ℂ | ∃ z, (orbit c z q).1 = z ∧ ‖(orbit c z q).2‖ = r}

@[expose] public def neutral : Set ℂ := ⋃ n : ℕ, level (n+1) 1

public lemma measurable_level (q : ℕ) (r : ℝ) : MeasurableSet (level q r) := by
  let S := {w : ℂ × ℂ | (orbit w.1 w.2 q).1 = w.2} ∩
    {w : ℂ × ℂ | ‖(orbit w.1 w.2 q).2‖ = r}
  have closed : IsClosed S :=
    (isClosed_eq (continuous_orbit q).fst continuous_snd).inter
      (isClosed_eq (continuous_orbit q).snd.norm continuous_const)
  have eq : level q r = Prod.fst '' S := by
    ext c
    constructor
    · rintro ⟨z, h, d⟩
      exact ⟨(c,z), ⟨h, d⟩, rfl⟩
    · rintro ⟨⟨_,z⟩, ⟨h,d⟩, rfl⟩
      exact ⟨z, h, d⟩
  have sig := isSigmaCompact_univ.of_isClosed_subset closed (subset_univ _)
  obtain ⟨K, hK, e⟩ := sig.image continuous_fst
  rw [eq, ← e]
  exact MeasurableSet.iUnion fun i ↦ (hK i).measurableSet

public lemma orbit_conj (c z : ℂ) (q : ℕ) :
    (orbit (conj c) (conj z) q).1 = conj (orbit c z q).1 ∧
    (orbit (conj c) (conj z) q).2 = conj (orbit c z q).2 := by
  induction q with
  | zero => simp [orbit]
  | succ n ih => simp [orbit, quad, ih.1, ih.2, map_ofNat]

/-- The pair relation only asserts that two periodic multipliers have
the indicated product. They need not belong to conjugate points. -/
@[expose] public def pairAt (c t : ℂ) (q : ℕ) :=
  ∃ x y, (orbit c x q).1 = x ∧ (orbit (conj c) y q).1 = y ∧
    t = (orbit c x q).2 * (orbit (conj c) y q).2

public lemma pair_of_level {c : ℂ} {q : ℕ} {r : ℝ} (hc : c ∈ level q r) :
    pairAt c ((r : ℂ)^2) q := by
  obtain ⟨z, hz, he⟩ := hc
  refine ⟨z, conj z, hz, by rw [(orbit_conj _ _ _).1, hz], ?_⟩
  rw [(orbit_conj _ _ _).2, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
  push_cast
  rfl

private lemma at_origin (x : ℂ) (n : ℕ) :
    (orbit 0 x n).2*x = (2 : ℂ)^n * (orbit 0 x n).1 := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit, pow_succ]
    dsimp only [quad]
    linear_combination 2*(orbit 0 x n).1 * ih

private lemma origin_values {x : ℂ} {q : ℕ} (hq : 0 < q) (h : (orbit 0 x q).1 = x) :
    (orbit 0 x q).2 = 0 ∨ (orbit 0 x q).2 = 2^q := by
  by_cases e : x = 0
  · subst x
    have e (j : ℕ) : (orbit 0 0 j).1 = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => simp [orbit, quad, ih]
    cases q with
    | zero => omega
    | succ n => simp [orbit, e n]
  · exact Or.inr (mul_right_cancel₀ e (by rw [at_origin, h]))

public lemma origin_excluded {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ¬pairAt 0 ((r : ℂ)^2) q := by
  rintro ⟨x, y, hx, hy, e⟩
  rw [map_zero] at hy e
  rcases origin_values hq hx with a | a <;> rcases origin_values hq hy with b | b <;>
    rw [a,b] at e
  all_goals
    first
    | simp only [mul_zero, zero_mul] at e
      exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')) e
    | have le : r^2 = (2 : ℝ)^q * 2^q := by exact_mod_cast e
      have gt : (1 : ℝ) < 2^q := one_lt_pow₀ (by norm_num) hq.ne'
      nlinarith

/-- Restriction to a real affine line has a polynomial equation in
the real line parameter. One nonzero value makes the slice finite. -/
public theorem finite_line {q : ℕ} (hq : 0 < q) {b t : ℂ}
    (hb : ¬pairAt b t q) (v : ℂ) :
    {s : ℝ | pairAt (b + s*v) t q}.Finite := by
  let P : ℂ[X] := doubleRes (C b + X * C v) (C (conj b) + X * C (conj v)) (C t) q
  have h (s : ℝ) : P.IsRoot (s : ℂ) ↔ pairAt (b + s*v) t q := by
    change evalRingHom (s : ℂ) P = 0 ↔ _
    unfold P
    rw [doubleRes_iff _ _ _ _ hq]
    simp [pairAt]
    rw [mul_comm v, mul_comm (conj v)]
  have ne : P ≠ 0 := by
    intro he
    have z := (h 0).mp (by simp [he, IsRoot.def])
    exact hb (by simpa using z)
  have hf := (Polynomial.finite_setOfPred_isRoot ne).preimage Complex.ofReal_injective.injOn
  exact hf.subset fun s hs ↦ (h s).mpr hs

/-- Fubini with a finite number of possibly bad vertical sections. -/
private lemma area_zero_of_sections {S : Set ℂ} (hS : MeasurableSet S)
    (h : ∀ᵐ x : ℝ ∂volume, {y : ℝ | (x : ℂ) + y*Complex.I ∈ S}.Finite) :
    volume S = 0 := by
  have hp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  rw [← hp.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (Complex.measurableEquivRealProd.symm.measurable hS)]
  refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero_fun
  filter_upwards [h] with x hx
  refine Set.Finite.measure_zero ?_ _
  exact hx.subset fun y hy ↦ by
    simpa only [mem_preimage, mem_ofPred, Complex.measurableEquivRealProd_symm_apply,
      Complex.mk_eq_add_mul_I] using hy

/-- For fixed q and any fixed r in (0,1], the locus of q-periodic
points with multiplier of modulus r has planar area zero in parameter space. -/
public theorem level_null {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    volume (level q r) = 0 := by
  apply area_zero_of_sections (measurable_level q r)
  have h : ∀ᵐ x : ℝ ∂volume, ¬pairAt (x : ℂ) ((r : ℂ)^2) q := by
    rw [ae_iff]
    simpa using (finite_line hq (origin_excluded hq hr hr') 1).measure_zero volume
  filter_upwards [h] with x hx
  exact (finite_line hq hx Complex.I).subset fun _ hy ↦ pair_of_level hy

/-- Countably many periods but all neutral multipliers, including those
of irrational argument. -/
public theorem neutral_null : volume neutral = 0 :=
  measure_iUnion_null fun n ↦ level_null (Nat.succ_pos n) zero_lt_one le_rfl

end
end MandelbrotArea.Periods
