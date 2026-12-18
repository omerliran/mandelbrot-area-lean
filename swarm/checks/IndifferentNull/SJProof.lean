import SJStatement
/- Adapted from https://github.com/omerliran/mandelbrot-area-lean/tree/ba84900a24dc91ee57af119a9e9bd8b424192805
   Attracting, AllPeriods, Eliminate and Neutral. The statement and shared definitions are supplied by the swarm. -/
namespace MandelbrotArea
open Function
theorem quad_deriv (c z : ℂ) : HasDerivAt (quad c) (2 * z) z := by
  unfold quad
  simpa using (hasDerivAt_pow 2 z).add_const c

namespace Periods
lemma state (c z : ℂ) (n : ℕ) :
    (orbit c z n).1 = (quad c)^[n] z ∧
    HasDerivAt ((quad c)^[n]) (orbit c z n).2 z := by
  induction n with
  | zero => exact ⟨rfl, hasDerivAt_id _⟩
  | succ n ih =>
    simp only [orbit, ih.1, iterate_succ']
    exact ⟨rfl, (quad_deriv c _).comp z ih.2⟩

lemma continuous_orbit (n : ℕ) :
    Continuous (fun w : ℂ × ℂ ↦ orbit w.1 w.2 n) := by
  induction n with
  | zero => exact continuous_snd.prodMk continuous_const
  | succ n ih =>
    exact ((ih.fst.pow 2).add continuous_fst).prodMk
      ((continuous_const.mul ih.fst).mul ih.snd)

end Periods
end MandelbrotArea
/-!
# Eliminate the periodic points from the multiplier test

Given two parameters and a period q, form a double resultant. Its
roots in the last argument are exactly the products of a multiplier at
the first parameter with a multiplier at the second. Operations are over
an arbitrary domain to allow specialization to any parameter line.
-/

open Polynomial
open scoped ComplexConjugate

namespace MandelbrotArea.Periods

noncomputable section

variable {R : Type*} [CommRing R]

/-- Iterate in the polynomial ring with indeterminate initial point. -/
def iteratePoly (c : R) : ℕ → R[X]
  | 0 => X
  | n+1 => iteratePoly c n ^ 2 + C c

/-- Derivative in the initial point. -/
def multiplierPoly (c : R) : ℕ → R[X]
  | 0 => 1
  | n+1 => 2 * iteratePoly c n * multiplierPoly c n

def periodPoly (c : R) (q : ℕ) := iteratePoly c q - X

private lemma poly_degree [IsDomain R] (c : R) (q : ℕ) :
    (iteratePoly c q).Monic ∧ (iteratePoly c q).natDegree = 2^q := by
  induction q with
  | zero => simp [iteratePoly]
  | succ q ih =>
    have h : (C c).natDegree < (iteratePoly c q ^ 2).natDegree := by
      rw [natDegree_C, natDegree_pow, ih.2]
      positivity
    rw [iteratePoly, natDegree_add_eq_left_of_natDegree_lt h, natDegree_pow, ih.2, pow_succ' 2 q]
    exact ⟨(ih.1.pow 2).add_of_left (degree_lt_degree h), rfl⟩

lemma monic_period [IsDomain R] (c : R) {q : ℕ} (hq : 0 < q) :
    (periodPoly c q).Monic := by
  refine (poly_degree c q).1.sub_of_left (degree_lt_degree ?_)
  rw [natDegree_X, (poly_degree c q).2]
  exact one_lt_pow₀ (by decide) hq.ne'

private lemma eval_orbit (φ : R →+* ℂ) (c : R) (z : ℂ) (q : ℕ) :
    eval₂RingHom φ z (iteratePoly c q) = (orbit (φ c) z q).1 ∧
    eval₂RingHom φ z (multiplierPoly c q) = (orbit (φ c) z q).2 := by
  induction q with
  | zero => simp [iteratePoly, multiplierPoly, orbit]
  | succ q ih =>
    rw [iteratePoly, multiplierPoly, map_add, map_pow, map_mul, map_mul, map_ofNat,
      ih.1, ih.2, orbit]
    simp [quad]

private lemma period_eval (φ : R →+* ℂ) (c : R) (z : ℂ) (q : ℕ) :
    eval₂RingHom φ z (periodPoly c q) = 0 ↔ (orbit (φ c) z q).1 = z := by
  rw [periodPoly, map_sub, (eval_orbit φ c z q).1, sub_eq_zero]
  simp

/-- Specialization need not preserve the degree of the second polynomial.
Monicity of the first one suffices. -/
private lemma common (φ : R →+* ℂ) (f g : R[X]) (hf : f.Monic) :
    φ (resultant f g) = 0 ↔
      ∃ z : ℂ, eval₂RingHom φ z f = 0 ∧ eval₂RingHom φ z g = 0 := by
  have h := resultant_eq_prod_eval (f.map φ) (g.map φ) g.natDegree natDegree_map_le
    (IsAlgClosed.splits _)
  rw [hf.natDegree_map, resultant_map_map, (hf.map φ).leadingCoeff, one_pow, one_mul] at h
  rw [h, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  simp only [mem_roots (hf.map φ).ne_zero, Polynomial.IsRoot.def, eval_map, coe_eval₂RingHom]

def innerRes (d m t : R) (q : ℕ) : R :=
  resultant (periodPoly d q) (C t - C m * multiplierPoly d q)

lemma inner_iff [IsDomain R] (φ : R →+* ℂ) (d m t : R) {q : ℕ} (hq : 0 < q) :
    φ (innerRes d m t q) = 0 ↔
      ∃ y, (orbit (φ d) y q).1 = y ∧ φ t = φ m * (orbit (φ d) y q).2 := by
  rw [innerRes, common φ _ _ (monic_period _ hq)]
  simp only [period_eval, map_sub, map_mul, (eval_orbit φ d _ q).2, sub_eq_zero]
  simp

/-- A polynomial in the input parameters and target product t. -/
def doubleRes (c d t : R) (q : ℕ) : R :=
  resultant (periodPoly c q) (innerRes (C d) (multiplierPoly c q) (C t) q)

theorem doubleRes_iff [IsDomain R] (φ : R →+* ℂ) (c d t : R) {q : ℕ} (hq : 0 < q) :
    φ (doubleRes c d t q) = 0 ↔
      ∃ x y, (orbit (φ c) x q).1 = x ∧ (orbit (φ d) y q).1 = y ∧
        φ t = (orbit (φ c) x q).2 * (orbit (φ d) y q).2 := by
  rw [doubleRes, common φ _ _ (monic_period _ hq)]
  simp only [period_eval, inner_iff _ _ _ _ hq, (eval_orbit φ c _ q).2]
  simp

end
end MandelbrotArea.Periods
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
def level (q : ℕ) (r : ℝ) :=
  {c : ℂ | ∃ z, (orbit c z q).1 = z ∧ ‖(orbit c z q).2‖ = r}

def neutral : Set ℂ := ⋃ n : ℕ, level (n+1) 1

lemma measurable_level (q : ℕ) (r : ℝ) : MeasurableSet (level q r) := by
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

lemma orbit_conj (c z : ℂ) (q : ℕ) :
    (orbit (conj c) (conj z) q).1 = conj (orbit c z q).1 ∧
    (orbit (conj c) (conj z) q).2 = conj (orbit c z q).2 := by
  induction q with
  | zero => simp [orbit]
  | succ n ih => simp [orbit, quad, ih.1, ih.2, map_ofNat]

/-- The pair relation only asserts that two periodic multipliers have
the indicated product. They need not belong to conjugate points. -/
def pairAt (c t : ℂ) (q : ℕ) :=
  ∃ x y, (orbit c x q).1 = x ∧ (orbit (conj c) y q).1 = y ∧
    t = (orbit c x q).2 * (orbit (conj c) y q).2

lemma pair_of_level {c : ℂ} {q : ℕ} {r : ℝ} (hc : c ∈ level q r) :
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

lemma origin_excluded {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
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
theorem finite_line {q : ℕ} (hq : 0 < q) {b t : ℂ}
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
theorem level_null {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    volume (level q r) = 0 := by
  apply area_zero_of_sections (measurable_level q r)
  have h : ∀ᵐ x : ℝ ∂volume, ¬pairAt (x : ℂ) ((r : ℂ)^2) q := by
    rw [ae_iff]
    simpa using (finite_line hq (origin_excluded hq hr hr') 1).measure_zero volume
  filter_upwards [h] with x hx
  exact (finite_line hq hx Complex.I).subset fun _ hy ↦ pair_of_level hy

/-- Countably many periods but all neutral multipliers, including those
of irrational argument. -/
theorem neutral_null : volume neutral = 0 :=
  measure_iUnion_null fun n ↦ level_null (Nat.succ_pos n) zero_lt_one le_rfl

end
end MandelbrotArea.Periods

namespace MandelbrotArea.Periods
open Set MeasureTheory

theorem indifferentNull : SJGoal.stmt := by
  refine measure_mono_null ?_ neutral_null
  rintro c ⟨q,z,hq,hz,hd⟩
  cases q with
  | zero => omega
  | succ n =>
    obtain ⟨e,d⟩ := state c z (n+1)
    exact mem_iUnion.mpr ⟨n,z,e.trans hz,by rwa [← d.deriv]⟩
end MandelbrotArea.Periods

theorem SJGoal.check : SJGoal.stmt := MandelbrotArea.Periods.indifferentNull
