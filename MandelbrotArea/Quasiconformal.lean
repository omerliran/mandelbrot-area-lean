module

public import MandelbrotArea.ExceptionalReduction
public import MandelbrotArea.QuadraticLike
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quasiconformal foundations, maximal returns, and Douady–Hubbard straightening reduction

Builds the foundational infrastructure for goal:dbffc095 (finitely renormalizable
reduction / Douady–Hubbard straightening) wired directly to QuadraticLike,
InfiniteReturns, and ExceptionalReduction:

* BeltramiCoeff: measurable Beltrami differentials μ with ||μ||_∞ ≤ k < 1,
  dilatation K = (1+k)/(1-k), and exact composition dilatation algebra
  K((k₁ + k₂)/(1 + k₁ k₂)) = K(k₁) K(k₂).
* NullPreservingOn and BimeasurableNullHomeo: planar null-set preservation for
  quasiconformal / conformal maps, proved unconditionally for every
  real-differentiable map, every analytic map, and every DiskMap from
  MandelbrotArea.QuadraticLike via Mathlib's Jacobian theorem.
* MaximalReturn dichotomy for ¬ Renorm.InfiniteReturns c: every at-most finitely
  renormalizable parameter either has no quadratic-like returns at all
  (Nonrenormalizable c) or has a strictly largest return period (MaximalReturn c n).
* HybridEquiv (connecting Renorm.QuadraticLike f U V to quad c') and
  StraighteningWindow (countable straightening reduction): proves that if
  volume NR = 0 and coreExceptional ∩ {c | ¬ InfiniteReturns c} is covered by
  NR plus countably many null-preserving straightening windows into NR, then
  volume (coreExceptional ∩ {c | ¬ InfiniteReturns c}) = 0, reducing
  volume exceptional = 0 solely to the infinitely renormalizable branch.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal

namespace MandelbrotArea.Periods.Quasiconformal
noncomputable section

/-! ### Beltrami coefficients and dilatation algebra -/

/-- A bounded measurable Beltrami coefficient μ : ℂ → ℂ with ||μ||_∞ ≤ k < 1. -/
public structure BeltramiCoeff where
  μ : ℂ → ℂ
  measurable : Measurable μ
  k : ℝ
  k_nonneg : 0 ≤ k
  k_lt_one : k < 1
  ae_bound : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k

namespace BeltramiCoeff

/-- Maximal dilatation K = (1 + k) / (1 - k) ≥ 1 associated with bound k < 1. -/
@[expose] public def dilatation (B : BeltramiCoeff) : ℝ :=
  (1 + B.k) / (1 - B.k)

public lemma dilatation_ge_one (B : BeltramiCoeff) : 1 ≤ B.dilatation := by
  unfold dilatation
  have hpos : 0 < 1 - B.k := by linarith [B.k_lt_one]
  rw [one_le_div hpos]
  linarith [B.k_nonneg]

public lemma dilatation_pos (B : BeltramiCoeff) : 0 < B.dilatation :=
  lt_of_lt_of_le zero_lt_one B.dilatation_ge_one

public lemma dilatation_eq_one_iff (B : BeltramiCoeff) : B.dilatation = 1 ↔ B.k = 0 := by
  unfold dilatation
  have hpos : 0 < 1 - B.k := by linarith [B.k_lt_one]
  rw [div_eq_one_iff_eq hpos.ne']
  constructor <;> intro h <;> linarith

public lemma k_eq_of_dilatation (B : BeltramiCoeff) :
    B.k = (B.dilatation - 1) / (B.dilatation + 1) := by
  unfold dilatation
  have hpos : 0 < 1 - B.k := by linarith [B.k_lt_one]
  have hne : 1 - B.k ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-- The zero (conformal) Beltrami coefficient μ ≡ 0 with dilatation 1. -/
@[expose] public def zero : BeltramiCoeff where
  μ := fun _ ↦ 0
  measurable := measurable_const
  k := 0
  k_nonneg := le_rfl
  k_lt_one := zero_lt_one
  ae_bound := Eventually.of_forall fun _ ↦ by simp

public lemma zero_dilatation : BeltramiCoeff.zero.dilatation = 1 := by
  simp [BeltramiCoeff.zero, dilatation]

end BeltramiCoeff

/-- Composition bound for Beltrami norms: if 0 ≤ k₁ < 1 and 0 ≤ k₂ < 1,
then (k₁ + k₂) / (1 + k₁ * k₂) < 1 and its dilatation is K₁ * K₂. -/
public lemma beltrami_comp_lt_one {k₁ k₂ : ℝ} (h1 : 0 ≤ k₁) (h1' : k₁ < 1)
    (h2 : 0 ≤ k₂) (h2' : k₂ < 1) : (k₁ + k₂) / (1 + k₁ * k₂) < 1 := by
  have hpos : 0 < 1 + k₁ * k₂ := by nlinarith
  rw [div_lt_one hpos]
  nlinarith

public lemma beltrami_comp_dilatation {k₁ k₂ : ℝ} (h1 : 0 ≤ k₁) (h1' : k₁ < 1)
    (h2 : 0 ≤ k₂) (h2' : k₂ < 1) :
    (1 + (k₁ + k₂) / (1 + k₁ * k₂)) / (1 - (k₁ + k₂) / (1 + k₁ * k₂)) =
      ((1 + k₁) / (1 - k₁)) * ((1 + k₂) / (1 - k₂)) := by
  have hpos1 : 1 - k₁ ≠ 0 := by linarith
  have hpos2 : 1 - k₂ ≠ 0 := by linarith
  have hpos12 : 1 + k₁ * k₂ ≠ 0 := by nlinarith
  have hden : 1 + k₁ * k₂ - (k₁ + k₂) ≠ 0 := by nlinarith
  field_simp [hpos1, hpos2, hpos12, hden]
  ring

/-! ### Null-preserving planar maps and conformal / differentiable maps -/

/-- Lusin's condition (N) on U: f sends planar Lebesgue null subsets of U to null sets. -/
@[expose] public def NullPreservingOn (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ S ⊆ U, volume S = 0 → volume (f '' S) = 0

public lemma NullPreservingOn.id (U : Set ℂ) : NullPreservingOn _root_.id U := by
  intro S _ hS
  simpa using hS

public lemma NullPreservingOn.comp {f g : ℂ → ℂ} {U V : Set ℂ}
    (hf : NullPreservingOn f V) (hg : NullPreservingOn g U) (hmap : MapsTo g U V) :
    NullPreservingOn (f ∘ g) U := by
  intro S hSU hS
  rw [image_comp]
  exact hf (g '' S) (image_subset_iff.mpr fun x hx ↦ hmap (hSU hx)) (hg S hSU hS)

public lemma NullPreservingOn.mono {f : ℂ → ℂ} {U₁ U₂ : Set ℂ}
    (hf : NullPreservingOn f U₂) (hsub : U₁ ⊆ U₂) : NullPreservingOn f U₁ :=
  fun S hS h0 ↦ hf S (hS.trans hsub) h0

/-- Every real-differentiable map on U ⊆ ℂ satisfies Lusin's condition (N). -/
public theorem nullPreservingOn_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℝ f U) : NullPreservingOn f U := by
  intro S hSU hS
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hf.mono hSU) hS

/-- Every complex-analytic map on an open set U ⊆ ℂ preserves planar Lebesgue null sets. -/
public theorem nullPreservingOn_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) : NullPreservingOn f U :=
  nullPreservingOn_of_differentiableOn
    (hf.differentiableOn.restrictScalars ℝ)

/-- Every conformal disk chart DiskMap φ U from QuadraticLike.lean preserves null sets on disk. -/
public theorem diskMap_nullPreserving {φ : ℂ → ℂ} {U : Set ℂ}
    (d : Renorm.DiskMap φ U) : NullPreservingOn φ Renorm.disk :=
  nullPreservingOn_of_analyticOnNhd d.analytic

/-- A bijection f : U → V between planar sets whose forward and backward directions
both preserve planar Lebesgue null sets (the measure-theoretic hallmark of planar
quasiconformal homeomorphisms). -/
public structure BimeasurableNullHomeo (f : ℂ → ℂ) (U V : Set ℂ) : Prop where
  bij : BijOn f U V
  forward_null : NullPreservingOn f U
  backward_null : ∀ T ⊆ V, volume T = 0 → volume (U ∩ f ⁻¹' T) = 0

public lemma BimeasurableNullHomeo.comp {f g : ℂ → ℂ} {U V W : Set ℂ}
    (hf : BimeasurableNullHomeo f V W) (hg : BimeasurableNullHomeo g U V) :
    BimeasurableNullHomeo (f ∘ g) U W where
  bij := hf.bij.comp hg.bij
  forward_null := hf.forward_null.comp hg.forward_null hg.bij.mapsTo
  backward_null := by
    intro T hTW hT
    have h1 : volume (V ∩ f ⁻¹' T) = 0 := hf.backward_null T hTW hT
    have h2 : volume (U ∩ g ⁻¹' (V ∩ f ⁻¹' T)) = 0 :=
      hg.backward_null (V ∩ f ⁻¹' T) inter_subset_left h1
    refine measure_mono_null ?_ h2
    intro x ⟨hxU, hfg⟩
    exact ⟨hxU, hg.bij.mapsTo hxU, hfg⟩

/-! ### Maximal renormalization period for ¬ Renorm.InfiniteReturns c -/

/-- Parameters with no quadratic-like return at any period n + 1. -/
@[expose] public def Nonrenormalizable (c : ℂ) : Prop :=
  ∀ n : ℕ, ¬ Renorm.HasReturn c n

/-- n is the strictly largest return period index of c under Renorm.HasReturn. -/
@[expose] public def MaximalReturn (c : ℂ) (n : ℕ) : Prop :=
  Renorm.HasReturn c n ∧ ∀ m : ℕ, n < m → ¬ Renorm.HasReturn c m

public lemma not_infiniteReturns_iff_finite_returns (c : ℂ) :
    ¬ Renorm.InfiniteReturns c ↔ {n : ℕ | Renorm.HasReturn c n}.Finite := by
  unfold Renorm.InfiniteReturns
  rw [Filter.frequently_atTop]
  constructor
  · intro h
    push Not at h
    obtain ⟨N, hN⟩ := h
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    by_contra hge
    exact hN n (Nat.le_of_not_lt hge) hn
  · intro hfin hfreq
    have hbdd : BddAbove {n : ℕ | Renorm.HasReturn c n} := hfin.bddAbove
    obtain ⟨N, hN⟩ := hbdd
    obtain ⟨m, hm, hret⟩ := hfreq (N + 1)
    have hle : m ≤ N := hN hret
    omega

/-- Unconditional dichotomy for ¬ Renorm.InfiniteReturns c: every at-most finitely
renormalizable parameter either has no returns at all (Nonrenormalizable c) or
admits a strictly largest return period index (MaximalReturn c n). -/
public theorem finitely_renormalizable_dichotomy {c : ℂ} (h : ¬ Renorm.InfiniteReturns c) :
    Nonrenormalizable c ∨ ∃ n : ℕ, MaximalReturn c n := by
  by_cases hne : ({n : ℕ | Renorm.HasReturn c n}).Nonempty
  · right
    have hfin : ({n : ℕ | Renorm.HasReturn c n}).Finite :=
      (not_infiniteReturns_iff_finite_returns c).mp h
    let F : Finset ℕ := hfin.toFinset
    have hFne : F.Nonempty := hfin.toFinset_nonempty.mpr hne
    refine ⟨F.max' hFne, ?_, ?_⟩
    · exact hfin.mem_toFinset.mp (Finset.max'_mem F hFne)
    · intro m hm hret
      have hle : m ≤ F.max' hFne := Finset.le_max' F m (hfin.mem_toFinset.mpr hret)
      omega
  · left
    intro n hret
    exact hne ⟨n, hret⟩

/-! ### Hybrid equivalence and Douady–Hubbard straightening reduction (goal:dbffc095) -/

/-- A hybrid-type null-preserving conjugacy between a quadratic-like map
(f, U, V) and the quadratic polynomial quad c' on a neighborhood of filled f U. -/
public structure HybridEquiv (f : ℂ → ℂ) (U V : Set ℂ) (c' : ℂ) where
  ql : Renorm.QuadraticLike f U V
  φ : ℂ → ℂ
  W : Set ℂ
  filled_sub : Renorm.filled f U ⊆ W
  W_sub : W ⊆ U
  homeo : BimeasurableNullHomeo φ W (φ '' W)
  conj : ∀ z ∈ W, f z ∈ W → φ (f z) = quad c' (φ z)

/-- A renormalization window W ⊆ M admitting a null-preserving straightening map χ : W → M
that sends exceptional parameters in W into a target non-renormalizable locus NR. -/
public structure StraighteningWindow (NR W : Set ℂ) where
  subset_M : W ⊆ M
  χ : ℂ → ℂ
  maps_M : MapsTo χ W M
  pullback_null : ∀ T ⊆ M, volume T = 0 → volume (W ∩ χ ⁻¹' T) = 0
  maps_exceptional : ∀ c ∈ W, c ∈ coreExceptional → χ c ∈ NR

/-- Douady–Hubbard countable straightening reduction (goal:dbffc095):
if volume NR = 0 (with NR ⊆ M) and every parameter in
coreExceptional ∩ {c | ¬ Renorm.InfiniteReturns c} either lies in NR or belongs
to one of countably many straightening windows W k into NR, then
volume (coreExceptional ∩ {c | ¬ Renorm.InfiniteReturns c}) = 0. -/
public theorem finitely_renormalizable_null_of_straightening {NR : Set ℂ}
    (hNR_sub : NR ⊆ M) (hNR_null : volume NR = 0)
    (W : ℕ → Set ℂ)
    (hW : ∀ k : ℕ, StraighteningWindow NR (W k))
    (hcov : coreExceptional ∩ {c | ¬ Renorm.InfiniteReturns c} ⊆ NR ∪ ⋃ k : ℕ, W k) :
    volume (coreExceptional ∩ {c | ¬ Renorm.InfiniteReturns c}) = 0 := by
  have hsub : coreExceptional ∩ {c | ¬ Renorm.InfiniteReturns c} ⊆
      NR ∪ ⋃ k : ℕ, (W k ∩ (hW k).χ ⁻¹' NR) := by
    intro c hc
    rcases hcov hc with hcNR | hcU
    · exact Or.inl hcNR
    · right
      obtain ⟨k, hck⟩ := mem_iUnion.mp hcU
      exact mem_iUnion.mpr ⟨k, hck, (hW k).maps_exceptional c hck hc.1⟩
  refine measure_mono_null hsub (measure_union_null hNR_null (measure_iUnion_null fun k ↦ ?_))
  exact (hW k).pullback_null NR hNR_sub hNR_null

/-- Combined reduction wired directly to ExceptionalReduction.exceptional_null_split:
under volume NR = 0 (goal:4f6cde68) and countable straightening windows (goal:dbffc095),
volume exceptional = 0 is equivalent to the infinitely renormalizable branch having area zero. -/
public theorem exceptional_null_iff_infiniteReturns_null_of_straightening {NR : Set ℂ}
    (hNR_sub : NR ⊆ M) (hNR_null : volume NR = 0)
    (W : ℕ → Set ℂ)
    (hW : ∀ k : ℕ, StraighteningWindow NR (W k))
    (hcov : coreExceptional ∩ {c | ¬ Renorm.InfiniteReturns c} ⊆ NR ∪ ⋃ k : ℕ, W k) :
    volume exceptional = 0 ↔
      volume (coreExceptional ∩ {c | Renorm.InfiniteReturns c}) = 0 := by
  rw [exceptional_null_split]
  have hfin := finitely_renormalizable_null_of_straightening hNR_sub hNR_null W hW hcov
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hfin⟩⟩

end
end MandelbrotArea.Periods.Quasiconformal
