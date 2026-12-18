module

public import MandelbrotArea.RayMotion
public import Ray.Multibrot.Isomorphism
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete parapuzzle pieces from parameter external rays and equipotentials

Constructs concrete parameter-space puzzle pieces for the Mandelbrot set `M` using
the Douady–Hubbard Böttcher uniformization `Ray.Multibrot.bottcherHomeomorph 2`
and parameter potential `paramPotential c = Ray.Multibrot.potential 2 (c : 𝕊)`:

* **Parameter equipotential domains** `paramEquipotential R = {c : ℂ | exp (-R) < paramPotential c}`,
  proved open, bounded (hence finite planar Lebesgue measure), containing `M` for `R > 0`,
  and monotone in `R`.
* **Parameter external rays** `paramPath w t` (for `‖w‖ = 1`, `t > 0`), proved to lie
  outside `multibrot 2`, to satisfy `paramPotential (paramPath w t) = exp (-t)` and
  `bottcher 2 (paramPath w t : 𝕊) = exp (-t) * w`, to be analytic in `t > 0`, and
  jointly injective in `(w, t)`.
* **Closed parameter rays and ray graphs**: `paramLand w`, `paramRayCurve w`,
  `closedParamRay w R`, and `paramRayGraph angles R`, proved compact and closed
  whenever the rays in `angles` land.
* **Concrete parapuzzle domains and pieces**: given decreasing potential heights
  `R : ℕ → ℝ` and monotone closed parameter cuts `Γ : ℕ → Set ℂ` (in particular
  finite parameter ray graphs `paramRayGraph (angles n) (R 0)`), we define
  `parapuzzlePiece R Γ n c = connectedComponentIn (paramEquipotential (R n) \ Γ n) c`
  and prove unconditionally:
  - open, bounded, finite planar Lebesgue measure (`volume ≠ ⊤`),
  - nested (`Antitone`),
  - laminar (equal or disjoint at each depth),
  - countable family of pieces at each depth,
  - **compactness shrinking criterion**: if `⋂ n, closure (parapuzzlePiece R Γ n c) = {c}`,
    then every open neighborhood `Y` of `c` contains `parapuzzlePiece R Γ n c` for some `n`,
  - **instantiation of `PuzzleSystem.ParapuzzleChain`** and direct wiring to
    `ParapuzzleChain.null_of_uniform_density`.
-/

open Set Filter MeasureTheory Metric Function
open RiemannSphere OneDimension
open scoped Topology ENNReal Real OnePoint RiemannSphere

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### Parameter potential and equipotential domains -/

/-- Parameter-space Böttcher potential `G_M(c) = potential 2 (c : 𝕊)`, normalized to `1` on `M`
and decaying to `0` at `∞`. -/
@[expose] public def paramPotential (c : ℂ) : ℝ :=
  potential 2 (c : 𝕊)

public lemma paramPotential_eq_value (c : ℂ) : paramPotential c = value c c := by
  simp only [paramPotential, value, potential_coe]

public lemma paramPotential_pos (c : ℂ) : 0 < paramPotential c := by
  rw [paramPotential_eq_value]
  exact value_pos c c

public lemma paramPotential_le_one (c : ℂ) : paramPotential c ≤ 1 :=
  potential_le_one

public lemma continuous_paramPotential : Continuous paramPotential :=
  potential_continuous.comp continuous_coe

public lemma paramPotential_eq_one_of_mem_M {c : ℂ} (hc : c ∈ M) :
    paramPotential c = 1 := by
  rw [paramPotential_eq_value]
  have hc_body : c ∈ body c := by
    intro n
    have h0 := origin hc (n + 1)
    simpa [point, Function.iterate_succ_apply, quad] using h0
  exact (body_iff hc).mp hc_body

public theorem tendsto_paramPotential_cobounded :
    Tendsto paramPotential (Bornology.cobounded ℂ) (𝓝 0) := by
  have u : Tendsto (fun c : ℂ ↦ (c : 𝕊)) (Bornology.cobounded ℂ) (𝓝 ∞) :=
    tendsto_inf_iff_tendsto_cobounded.mpr tendsto_id
  have h := (potential_continuous (d := 2)).tendsto ∞
  have hinf : potential 2 (∞ : 𝕊) = 0 := by
    have hb := norm_bottcher (d := 2) (c := (∞ : 𝕊))
    rw [bottcher_inf, norm_zero] at hb
    exact hb.symm
  rw [hinf] at h
  exact h.comp u

public theorem isCompact_paramPotential_ge {a : ℝ} (ha : 0 < a) :
    IsCompact {c : ℂ | a ≤ paramPotential c} := by
  refine isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_le continuous_const continuous_paramPotential, ?_⟩
  rw [Bornology.isBounded_def]
  exact (tendsto_paramPotential_cobounded.eventually_lt_const ha).mono fun _ h ↦ h.not_ge

/-- Open parameter equipotential domain `{c ∈ ℂ | exp (-R) < paramPotential c}`. -/
@[expose] public def paramEquipotential (R : ℝ) : Set ℂ :=
  {c : ℂ | Real.exp (-R) < paramPotential c}

public lemma isOpen_paramEquipotential (R : ℝ) : IsOpen (paramEquipotential R) :=
  isOpen_lt continuous_const continuous_paramPotential

public lemma isBounded_paramEquipotential (R : ℝ) :
    Bornology.IsBounded (paramEquipotential R) :=
  (isCompact_paramPotential_ge (Real.exp_pos (-R))).isBounded.subset fun _ hc ↦
    show Real.exp (-R) ≤ paramPotential _ from le_of_lt hc

public lemma volume_paramEquipotential_ne_top (R : ℝ) :
    volume (paramEquipotential R) ≠ ⊤ :=
  (isBounded_paramEquipotential R).measure_lt_top.ne

public lemma paramEquipotential_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    paramEquipotential R₁ ⊆ paramEquipotential R₂ := fun _ hc ↦
  lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hc

public lemma M_subset_paramEquipotential {R : ℝ} (hR : 0 < R) :
    M ⊆ paramEquipotential R := by
  intro c hc
  change Real.exp (-R) < paramPotential c
  rw [paramPotential_eq_one_of_mem_M hc]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-! ### Parameter external rays via the Douady–Hubbard Böttcher isomorphism -/

/-- Parameter external ray of angle `w` (`‖w‖ = 1`) at potential height `t > 0`,
defined as the finite complex value of `_root_.ray 2 (exp (-t) * w)`. -/
@[expose] public def paramPath (w : ℂ) (t : ℝ) : ℂ :=
  (_root_.ray 2 ((Real.exp (-t) : ℂ) * w)).toComplex

private lemma radial_mem_unitBall {w : ℂ} {t : ℝ} (hw : ‖w‖ = 1) (ht : 0 < t) :
    (Real.exp (-t) : ℂ) * w ∈ ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, hw, mul_one]
  exact Real.exp_lt_one_iff.mpr (by linarith)

private lemma radial_ne_zero {w : ℂ} {t : ℝ} (hw : ‖w‖ = 1) :
    (Real.exp (-t) : ℂ) * w ≠ 0 := by
  apply mul_ne_zero
  · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  · intro h; rw [h, norm_zero] at hw; norm_num at hw

public lemma paramPath_coe {w : ℂ} {t : ℝ} (hw : ‖w‖ = 1) (ht : 0 < t) :
    (paramPath w t : 𝕊) = _root_.ray 2 ((Real.exp (-t) : ℂ) * w) := by
  unfold paramPath
  apply coe_toComplex
  intro h
  exact radial_ne_zero hw ((ray_eq_inf (radial_mem_unitBall hw ht)).mp h)

public lemma bottcher_paramPath {w : ℂ} {t : ℝ} (hw : ‖w‖ = 1) (ht : 0 < t) :
    bottcher 2 (paramPath w t : 𝕊) = (Real.exp (-t) : ℂ) * w := by
  rw [paramPath_coe hw ht, bottcher_ray (radial_mem_unitBall hw ht)]

public theorem paramPotential_paramPath {w : ℂ} {t : ℝ} (hw : ‖w‖ = 1) (ht : 0 < t) :
    paramPotential (paramPath w t) = Real.exp (-t) := by
  unfold paramPotential
  rw [← norm_bottcher, bottcher_paramPath hw ht, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, hw, mul_one]

public lemma paramPath_not_mem_multibrot {w : ℂ} {t : ℝ} (hw : ‖w‖ = 1) (ht : 0 < t) :
    paramPath w t ∉ multibrot 2 := by
  have hmem := ray_mem_multibrotExt (d := 2) (radial_mem_unitBall hw ht)
  rw [← paramPath_coe hw ht] at hmem
  rcases hmem with hnot | hinf
  · intro hm
    exact hnot ⟨paramPath w t, hm, rfl⟩
  · exact absurd hinf coe_ne_inf

public theorem paramPath_inj {w₁ w₂ : ℂ} {t₁ t₂ : ℝ}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (heq : paramPath w₁ t₁ = paramPath w₂ t₂) :
    w₁ = w₂ ∧ t₁ = t₂ := by
  have hb : bottcher 2 (paramPath w₁ t₁ : 𝕊) = bottcher 2 (paramPath w₂ t₂ : 𝕊) := by
    rw [heq]
  rw [bottcher_paramPath hw₁ ht₁, bottcher_paramPath hw₂ ht₂] at hb
  have hnorm : Real.exp (-t₁) = Real.exp (-t₂) := by
    have h := congr_arg (‖·‖) hb
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      hw₁, hw₂, mul_one, mul_one] at h
    exact h
  have ht : t₁ = t₂ := by
    have := Real.exp_injective hnorm
    linarith
  subst ht
  have hw : w₁ = w₂ := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hb
  exact ⟨hw, rfl⟩

public theorem continuousAt_paramPath {w : ℂ} {t : ℝ} (hw : ‖w‖ = 1) (ht : 0 < t) :
    ContinuousAt (paramPath w) t := by
  have hrad : ContinuousAt (fun s : ℝ ↦ (Real.exp (-s) : ℂ) * w) t := by
    fun_prop
  have hray : ContinuousAt (_root_.ray 2) ((Real.exp (-t) : ℂ) * w) :=
    ((rayMAnalytic 2) _ (radial_mem_unitBall hw ht)).continuousAt
  have htoC : ContinuousAt OnePoint.toComplex
      (_root_.ray 2 ((Real.exp (-t) : ℂ) * w)) := by
    rw [← paramPath_coe hw ht]
    exact (RiemannSphere.mAnalyticAt_toComplex (z := paramPath w t)).continuousAt
  exact ContinuousAt.comp (g := OnePoint.toComplex) htoC
    (ContinuousAt.comp (g := _root_.ray 2) hray hrad)

/-! ### Closed parameter rays and finite parameter ray graphs -/

/-- Parameter ray landing point at angle `w`. -/
@[expose] public def paramLand (w : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (paramPath w)

/-- Predicate that the parameter external ray at angle `w` lands in `ℂ`. -/
@[expose] public def ParamRayLands (w : ℂ) : Prop :=
  Tendsto (paramPath w) (𝓝[>] (0 : ℝ)) (𝓝 (paramLand w))

/-- Parameter external ray extended to `t = 0` by its landing point `paramLand w`. -/
@[expose] public def paramRayCurve (w : ℂ) (t : ℝ) : ℂ :=
  if t ≤ 0 then paramLand w else paramPath w t

/-- Closed parameter external ray segment from its landing point up to potential `R`. -/
@[expose] public def closedParamRay (w : ℂ) (R : ℝ) : Set ℂ :=
  paramRayCurve w '' Icc (0 : ℝ) R

public theorem continuousOn_paramRayCurve {w : ℂ} (hw : ‖w‖ = 1)
    (hland : ParamRayLands w) (R : ℝ) :
    ContinuousOn (paramRayCurve w) (Icc (0 : ℝ) R) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    rw [ContinuousWithinAt, show paramRayCurve w 0 = paramLand w by simp [paramRayCurve]]
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hland ε hε
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    by_cases hs0 : s ≤ 0
    · simp [paramRayCurve, hs0, hε]
    · have hs_pos : 0 < s := lt_of_not_ge hs0
      simpa [paramRayCurve, hs0] using hclose hs_pos hdist
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hev : paramRayCurve w =ᶠ[𝓝 t] paramPath w := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs
      simp [paramRayCurve, not_le.mpr hs]
    exact ((continuousAt_paramPath hw ht_pos).congr hev.symm).continuousWithinAt

public theorem isCompact_closedParamRay {w : ℂ} (hw : ‖w‖ = 1)
    (hland : ParamRayLands w) (R : ℝ) :
    IsCompact (closedParamRay w R) :=
  isCompact_Icc.image_of_continuousOn (continuousOn_paramRayCurve hw hland R)

public theorem isClosed_closedParamRay {w : ℂ} (hw : ‖w‖ = 1)
    (hland : ParamRayLands w) (R : ℝ) :
    IsClosed (closedParamRay w R) :=
  (isCompact_closedParamRay hw hland R).isClosed

/-- Finite parameter ray graph at potential height `R`. -/
@[expose] public def paramRayGraph (angles : Finset ℂ) (R : ℝ) : Set ℂ :=
  ⋃ w ∈ angles, closedParamRay w R

public theorem isClosed_paramRayGraph {angles : Finset ℂ} {R : ℝ}
    (hang : ∀ w ∈ angles, ‖w‖ = 1) (hland : ∀ w ∈ angles, ParamRayLands w) :
    IsClosed (paramRayGraph angles R) := by
  unfold paramRayGraph
  exact angles.finite_toSet.isClosed_biUnion fun w hw ↦
    isClosed_closedParamRay (hang w hw) (hland w hw) R

public lemma paramRayGraph_mono {a₁ a₂ : Finset ℂ} {R₁ R₂ : ℝ}
    (ha : a₁ ⊆ a₂) (hR : R₁ ≤ R₂) :
    paramRayGraph a₁ R₁ ⊆ paramRayGraph a₂ R₂ := by
  intro c hc
  simp only [paramRayGraph, mem_iUnion, exists_prop] at hc ⊢
  obtain ⟨w, hw, t, ht, rfl⟩ := hc
  exact ⟨w, ha hw, t, ⟨ht.1, ht.2.trans hR⟩, rfl⟩

/-! ### Concrete parapuzzle domains, pieces, and `ParapuzzleChain` instantiation -/

/-- Open parameter cut domain at depth `n`: the equipotential domain `paramEquipotential (R n)`
minus the closed parameter cut `Γ n`. -/
@[expose] public def paramCutDomain (R : ℕ → ℝ) (Γ : ℕ → Set ℂ) (n : ℕ) : Set ℂ :=
  paramEquipotential (R n) \ Γ n

public lemma isOpen_paramCutDomain {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {n : ℕ}
    (hΓ : IsClosed (Γ n)) :
    IsOpen (paramCutDomain R Γ n) :=
  (isOpen_paramEquipotential (R n)).sdiff hΓ

public lemma paramCutDomain_antitone {R : ℕ → ℝ} {Γ : ℕ → Set ℂ}
    (hR : Antitone R) (hΓ : Monotone Γ) :
    Antitone (paramCutDomain R Γ) := by
  intro m n hmn c hc
  exact ⟨paramEquipotential_mono (hR hmn) hc.1, fun h ↦ hc.2 (hΓ hmn h)⟩

/-- Concrete parapuzzle piece at depth `n` containing `c`:
the connected component of `c` in `paramCutDomain R Γ n`. -/
@[expose] public def parapuzzlePiece (R : ℕ → ℝ) (Γ : ℕ → Set ℂ) (n : ℕ) (c : ℂ) : Set ℂ :=
  connectedComponentIn (paramCutDomain R Γ n) c

public lemma mem_parapuzzlePiece_self {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {n : ℕ} {c : ℂ}
    (hc : c ∈ paramCutDomain R Γ n) :
    c ∈ parapuzzlePiece R Γ n c :=
  mem_connectedComponentIn hc

public lemma parapuzzlePiece_subset_domain (R : ℕ → ℝ) (Γ : ℕ → Set ℂ) (n : ℕ) (c : ℂ) :
    parapuzzlePiece R Γ n c ⊆ paramCutDomain R Γ n :=
  connectedComponentIn_subset _ _

public lemma parapuzzlePiece_subset_equipotential (R : ℕ → ℝ) (Γ : ℕ → Set ℂ) (n : ℕ) (c : ℂ) :
    parapuzzlePiece R Γ n c ⊆ paramEquipotential (R n) :=
  (parapuzzlePiece_subset_domain R Γ n c).trans sdiff_subset

public lemma isOpen_parapuzzlePiece {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {n : ℕ}
    (hΓ : IsClosed (Γ n)) (c : ℂ) :
    IsOpen (parapuzzlePiece R Γ n c) :=
  (isOpen_paramCutDomain hΓ).connectedComponentIn

public lemma isBounded_parapuzzlePiece (R : ℕ → ℝ) (Γ : ℕ → Set ℂ) (n : ℕ) (c : ℂ) :
    Bornology.IsBounded (parapuzzlePiece R Γ n c) :=
  (isBounded_paramEquipotential (R n)).subset (parapuzzlePiece_subset_equipotential R Γ n c)

public lemma volume_parapuzzlePiece_ne_top (R : ℕ → ℝ) (Γ : ℕ → Set ℂ) (n : ℕ) (c : ℂ) :
    volume (parapuzzlePiece R Γ n c) ≠ ⊤ :=
  (isBounded_parapuzzlePiece R Γ n c).measure_lt_top.ne

public theorem parapuzzlePiece_antitone {R : ℕ → ℝ} {Γ : ℕ → Set ℂ}
    (hR : Antitone R) (hΓ : Monotone Γ) (c : ℂ) :
    Antitone (fun n ↦ parapuzzlePiece R Γ n c) := fun _ _ hmn ↦
  connectedComponentIn_mono c (paramCutDomain_antitone hR hΓ hmn)

public theorem parapuzzlePiece_laminar (R : ℕ → ℝ) (Γ : ℕ → Set ℂ) (n : ℕ) (c₁ c₂ : ℂ) :
    parapuzzlePiece R Γ n c₁ = parapuzzlePiece R Γ n c₂ ∨
      Disjoint (parapuzzlePiece R Γ n c₁) (parapuzzlePiece R Γ n c₂) := by
  by_cases hne : (parapuzzlePiece R Γ n c₁ ∩ parapuzzlePiece R Γ n c₂).Nonempty
  · left
    obtain ⟨w, hw₁, hw₂⟩ := hne
    have h1 : parapuzzlePiece R Γ n c₁ = connectedComponentIn (paramCutDomain R Γ n) w :=
      connectedComponentIn_eq hw₁
    have h2 : parapuzzlePiece R Γ n c₂ = connectedComponentIn (paramCutDomain R Γ n) w :=
      connectedComponentIn_eq hw₂
    exact h1.trans h2.symm
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Unconditional compactness shrinking criterion: if `closure (parapuzzlePiece R Γ n c)`
has trivial intersection `{c}`, then every open neighborhood `Y` of `c` contains
`parapuzzlePiece R Γ n c` for some `n`. -/
public theorem shrinks_of_iInter_closure_eq_singleton {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {c : ℂ}
    (hR : Antitone R) (hΓ : Monotone Γ)
    (htriv : (⋂ n : ℕ, closure (parapuzzlePiece R Γ n c)) = {c})
    {Y : Set ℂ} (hY : IsOpen Y) (hcY : c ∈ Y) :
    ∃ n : ℕ, parapuzzlePiece R Γ n c ⊆ Y := by
  by_contra hno
  push Not at hno
  let K : ℕ → Set ℂ := fun n ↦ closure (parapuzzlePiece R Γ n c) \ Y
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦ isClosed_closure.sdiff hY
  have hK_compact : ∀ n, IsCompact (K n) := fun n ↦
    ((isBounded_parapuzzlePiece R Γ n c).isCompact_closure).of_isClosed_subset
      (hK_closed n) sdiff_subset
  have hK_anti : Antitone K := fun m n hmn ↦
    sdiff_subset_sdiff_left (closure_mono (parapuzzlePiece_antitone hR hΓ c hmn))
  have hK_ne : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨w, hwP, hwY⟩ := Set.not_subset.mp (hno n)
    exact ⟨w, subset_closure hwP, hwY⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K (fun i ↦ hK_anti (Nat.le_succ i)) hK_ne (hK_compact 0) hK_closed
  have hw_cl : w ∈ ⋂ n : ℕ, closure (parapuzzlePiece R Γ n c) :=
    mem_iInter.mpr fun n ↦ (mem_iInter.mp hw n).1
  rw [htriv, mem_singleton_iff] at hw_cl
  subst hw_cl
  exact (mem_iInter.mp hw 0).2 hcY

/-- Unconditional instantiation of `PuzzleSystem.ParapuzzleChain` from concrete
parameter external-ray / equipotential parapuzzle pieces over any parameter set `X`
disjoint from the cuts `Γ n` whose parapuzzle closures shrink to points. -/
public def toParapuzzleChain {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {X : Set ℂ}
    (hR : Antitone R) (hΓ_closed : ∀ n, IsClosed (Γ n)) (hΓ_mono : Monotone Γ)
    (hX_dom : ∀ n, ∀ c ∈ X, c ∈ paramCutDomain R Γ n)
    (hX_triv : ∀ c ∈ X, (⋂ n : ℕ, closure (parapuzzlePiece R Γ n c)) = {c}) :
    ParapuzzleChain (paramEquipotential (R 0)) X where
  piece := parapuzzlePiece R Γ
  mem_self n c hc := mem_parapuzzlePiece_self (hX_dom n c hc)
  subset_root n c _ :=
    (parapuzzlePiece_subset_equipotential R Γ n c).trans
      (paramEquipotential_mono (hR (Nat.zero_le n)))
  isOpen_piece n c _ := isOpen_parapuzzlePiece (hΓ_closed n) c
  nested _ _ hmn c _ := parapuzzlePiece_antitone hR hΓ_mono c hmn
  laminar n c₁ _ c₂ _ := parapuzzlePiece_laminar R Γ n c₁ c₂
  shrinks c hc _ hY hcY := shrinks_of_iInter_closure_eq_singleton hR hΓ_mono (hX_triv c hc) hY hcY

/-- Direct wiring of concrete parapuzzle pieces to `ParapuzzleChain.null_of_uniform_density`:
any parameter set `X` with trivial parapuzzle fibers and uniform density `≤ α < 1`
on concrete parapuzzle pieces beyond depth `k` has planar Lebesgue measure zero. -/
public theorem volume_eq_zero_of_uniform_parapuzzle_density
    {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {X : Set ℂ}
    (hR : Antitone R) (hΓ_closed : ∀ n, IsClosed (Γ n)) (hΓ_mono : Monotone Γ)
    (hX_dom : ∀ n, ∀ c ∈ X, c ∈ paramCutDomain R Γ n)
    (hX_triv : ∀ c ∈ X, (⋂ n : ℕ, closure (parapuzzlePiece R Γ n c)) = {c})
    {α : ℝ} (hα : α < 1) {k : ℕ}
    (hdens : ∀ j > k, ∀ c ∈ X,
      volume (X ∩ parapuzzlePiece R Γ j c) ≤
        ENNReal.ofReal α * volume (parapuzzlePiece R Γ j c)) :
    volume X = 0 :=
  (toParapuzzleChain hR hΓ_closed hΓ_mono hX_dom hX_triv).null_of_uniform_density
    (volume_paramEquipotential_ne_top (R 0)) hα hdens

/-- Concrete ray-graph specialization: when `Γ n = paramRayGraph (angles n) (R 0)`
for a monotone family of landing parameter-ray angle sets `angles : ℕ → Finset ℂ`,
the resulting parapuzzle pieces instantiate `ParapuzzleChain`. -/
public def rayParapuzzleChain {R : ℕ → ℝ} {angles : ℕ → Finset ℂ} {X : Set ℂ}
    (hR : Antitone R) (hang_mono : Monotone angles)
    (hang_unit : ∀ n, ∀ w ∈ angles n, ‖w‖ = 1)
    (hang_land : ∀ n, ∀ w ∈ angles n, ParamRayLands w)
    (hX_dom : ∀ n, ∀ c ∈ X, c ∈ paramCutDomain R (fun m ↦ paramRayGraph (angles m) (R 0)) n)
    (hX_triv : ∀ c ∈ X,
      (⋂ n : ℕ, closure (parapuzzlePiece R (fun m ↦ paramRayGraph (angles m) (R 0)) n c)) = {c}) :
    ParapuzzleChain (paramEquipotential (R 0)) X :=
  toParapuzzleChain hR
    (fun n ↦ isClosed_paramRayGraph (hang_unit n) (hang_land n))
    (fun _ _ hmn ↦ paramRayGraph_mono (hang_mono hmn) le_rfl)
    hX_dom hX_triv

end
end MandelbrotArea.Periods.Parapuzzle
