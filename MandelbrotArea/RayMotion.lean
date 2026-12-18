module

public import MandelbrotArea.HolomorphicMotion
public import MandelbrotArea.YoccozPuzzle
import Ray.Dynamics.Postcritical
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Multibrot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Unconditional holomorphic motion of dynamical external rays and equipotentials

Uses the joint holomorphicity of Böttcher external rays `(superF 2).ray` on
`(superF 2).ext` (from `Ray`) together with `JuliaPotential`, `JuliaRays`,
`YoccozPuzzle`, and the unconditional Mañé–Sad–Sullivan λ-lemma from
`HolomorphicMotion` to construct:

* Parameter-analyticity of dynamical external rays `c ↦ external c w` and
  `c ↦ path c w t` whenever `0 < ‖w‖ < (superF 2).p c`, extending `JuliaRays`
  beyond `c ∈ M` to open parameter disks around any `c₀ ∈ M`.
* The canonical Böttcher holomorphic motion `rayMotion c₀ c z = external c (Julia.coord c₀ z)`
  on any exterior annulus `exteriorAnnulus c₀ R t₀ = {z | exp (-R) ≤ value c₀ z ≤ exp (-t₀)}`,
  proved unconditionally to be a `BoundedHolomorphicMotion` on a parameter disk around
  any `c₀ ∈ M`, preserving potential levels, truncated external rays, and `quad`
  dynamics, with explicit holonomy `holonomy (rayMotion c₀) X c₁ c₂ = rayMotion c₁ c₂`.
* Closure of the open ray graph `openRayGraph c angles R` equals the closed Yoccoz
  ray graph `yoccozRayGraph c angles R` (under `Shrinking c`), so any uniformly
  bounded holomorphic motion of the open ray graph extends canonically via the
  λ-lemma (`motionExt`) to all of `yoccozRayGraph c₀ angles R` including its
  landing points.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real ContDiff

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere

/-! ### External rays on open parameter disks (beyond `c ∈ M`) -/

/-- Around any `c₀ ∈ M` and any `ρ < 1`, there is an open parameter disk on which
the critical potential `(superF 2).p c` stays strictly above `ρ`. -/
public theorem exists_ball_lt_critical_p {c₀ : ℂ} (hc₀ : c₀ ∈ M) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ ball c₀ δ, ρ < (superF 2).p c := by
  have hopen : IsOpen {c : ℂ | ρ < (superF 2).p c} :=
    (superF 2).lowerSemicontinuous_p.isOpen_preimage ρ
  have hmem : c₀ ∈ {c : ℂ | ρ < (superF 2).p c} := by
    change ρ < (superF 2).p c₀
    rwa [critical_height hc₀]
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen c₀ hmem
  exact ⟨δ, hδ, fun c hc ↦ hsub hc⟩

/-- Around any `c₀ ∈ M` and any `ρ < 1`, there is a closed parameter disk of positive
radius on which `ρ < (superF 2).p c`. -/
public theorem exists_closedBall_lt_critical_p {c₀ : ℂ} (hc₀ : c₀ ∈ M) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ closedBall c₀ δ, ρ < (superF 2).p c := by
  obtain ⟨δ, hδ, hball⟩ := exists_ball_lt_critical_p hc₀ hρ
  refine ⟨δ / 2, half_pos hδ, fun c hc ↦ hball c ?_⟩
  exact Metric.closedBall_subset_ball (half_lt_self hδ) hc

public lemma mem_ext_of_norm_lt_p {c w : ℂ} (hw : ‖w‖ < (superF 2).p c) :
    (c, w) ∈ (superF 2).ext := hw

public lemma external_coe_of_ext {c w : ℂ} (h0 : 0 < ‖w‖) (hw : ‖w‖ < (superF 2).p c) :
    (external c w : 𝕊) = (superF 2).ray c w := by
  apply coe_toComplex
  intro d
  have u := (superF 2).ray_potential (mem_ext_of_norm_lt_p hw)
  rw [d, Super.potential_a] at u
  exact h0.ne u

public lemma external_value_of_ext {c w : ℂ} (h0 : 0 < ‖w‖) (hw : ‖w‖ < (superF 2).p c) :
    value c (external c w) = ‖w‖ := by
  rw [value, external_coe_of_ext h0 hw, Super.ray_potential _ (mem_ext_of_norm_lt_p hw)]

public lemma coord_external_of_ext {c w : ℂ} (h0 : 0 < ‖w‖) (hw : ‖w‖ < (superF 2).p c) :
    Julia.coord c (external c w) = w := by
  rw [Julia.coord, external_coe_of_ext h0 hw, Super.bottcher_ray _ (mem_ext_of_norm_lt_p hw)]

public lemma external_injOn_of_ext (c : ℂ) :
    InjOn (external c) {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < (superF 2).p c} := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 := coord_external_of_ext hw₁.1 hw₁.2
  have h2 := coord_external_of_ext hw₂.1 hw₂.2
  rw [← h1, ← h2, heq]

public lemma external_continuousAt_prod {c w : ℂ} (h0 : 0 < ‖w‖)
    (hw : ‖w‖ < (superF 2).p c) :
    ContinuousAt (fun p : ℂ × ℂ ↦ external p.1 p.2) (c, w) := by
  have hray : ContinuousAt (uncurry (superF 2).ray) (c, w) :=
    ((superF 2).ray_mAnalytic (mem_ext_of_norm_lt_p hw)).continuousAt
  have htoC : ContinuousAt OnePoint.toComplex ((superF 2).ray c w) := by
    rw [← external_coe_of_ext h0 hw]
    exact continuousAt_toComplex
  exact htoC.comp (f := uncurry (superF 2).ray) hray

/-- Parameter-analyticity of `c ↦ external c w` whenever `0 < ‖w‖ < (superF 2).p c`. -/
public theorem external_analyticAt_param {c w : ℂ} (h0 : 0 < ‖w‖)
    (hw : ‖w‖ < (superF 2).p c) :
    AnalyticAt ℂ (fun c' ↦ external c' w) c := by
  have hm : ContMDiffAt I I ω (fun c' ↦ (superF 2).ray c' w) c :=
    ((superF 2).ray_mAnalytic (mem_ext_of_norm_lt_p hw)).along_fst
  have hm' := (mAnalyticAt_iff_of_boundaryless (I := I) (J := I)).mp hm
  have hchart : extChartAt I ((superF 2).ray c w) = coePartialEquiv.symm := by
    rw [← external_coe_of_ext h0 hw]
    exact RiemannSphere.extChartAt_coe
  have hfun : (fun c' ↦ external c' w) =
      (extChartAt I ((superF 2).ray c w) ∘ (fun c' ↦ (superF 2).ray c' w) ∘
        (extChartAt I c).symm) := by
    ext c'
    simp only [Function.comp_apply, hchart, extChartAt_eq_refl, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, coePartialEquiv_symm_apply, external]
  rw [hfun]
  simpa [extChartAt_eq_refl] using hm'.2

/-- Parameter-analyticity of the dynamical external ray point `c ↦ path c w t`
whenever `‖w‖ = 1`, `t > 0`, and `exp (-t) < (superF 2).p c`. -/
public theorem path_analyticAt_param {c w : ℂ} {t : ℝ} (hw : ‖w‖ = 1)
    (hρ : Real.exp (-t) < (superF 2).p c) :
    AnalyticAt ℂ (fun c' ↦ path c' w t) c := by
  have h0 : 0 < ‖(Real.exp (-t) : ℂ) * w‖ := by
    rw [radial_norm hw]
    exact Real.exp_pos (-t)
  have hlt : ‖(Real.exp (-t) : ℂ) * w‖ < (superF 2).p c := by
    rw [radial_norm hw]
    exact hρ
  exact external_analyticAt_param h0 hlt

/-- Dynamical conjugation for `external c` on `(superF 2).ext`:
`quad c (external c w) = external c (w ^ 2)` whenever `0 < ‖w‖ < (superF 2).p c`. -/
public theorem quad_external_of_ext {c w : ℂ} (h0 : 0 < ‖w‖)
    (hw : ‖w‖ < (superF 2).p c) :
    quad c (external c w) = external c (w ^ 2) := by
  have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw (superF 2).p_le_one
  have h0sq : 0 < ‖w ^ 2‖ := by rw [norm_pow]; exact pow_pos h0 2
  have hwsq : ‖w ^ 2‖ < (superF 2).p c := by
    rw [norm_pow]
    calc ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith
      _ < (superF 2).p c := hw
  apply OnePoint.coe_injective (X := ℂ)
  change ((f' 2 c)^[1] (external c w) : 𝕊) = (external c (w ^ 2) : 𝕊)
  rw [← f_f'_iter, external_coe_of_ext h0 hw, Super.ray_eqn_iter _ (mem_ext_of_norm_lt_p hw),
    external_coe_of_ext h0sq hwsq]
  norm_num

/-! ### Canonical Böttcher holomorphic motion `rayMotion` -/

/-- Canonical Böttcher motion from base parameter `c₀` to parameter `c`:
maps `z` in the exterior of `body c₀` to the point with the same Böttcher
coordinate in the dynamical plane of `quad c`. -/
@[expose] public def rayMotion (c₀ c z : ℂ) : ℂ :=
  external c (Julia.coord c₀ z)

/-- Exterior potential annulus `{z ∈ ℂ | exp (-R) ≤ value c₀ z ≤ exp (-t₀)}`
around the filled Julia set `body c₀`. Contains all equipotentials at heights
`r ∈ [t₀, R]` and all truncated external rays `path c₀ w '' Icc t₀ R`. -/
@[expose] public def exteriorAnnulus (c₀ : ℂ) (R t₀ : ℝ) : Set ℂ :=
  {z : ℂ | Real.exp (-R) ≤ value c₀ z ∧ value c₀ z ≤ Real.exp (-t₀)}

public lemma isCompact_exteriorAnnulus (c₀ : ℂ) (R t₀ : ℝ) :
    IsCompact (exteriorAnnulus c₀ R t₀) := by
  have hcomp : IsCompact {z : ℂ | Real.exp (-R) ≤ value c₀ z} :=
    value_compact c₀ (Real.exp_pos (-R))
  have hclosed : IsClosed {z : ℂ | value c₀ z ≤ Real.exp (-t₀)} :=
    isClosed_le (value_cont c₀) continuous_const
  exact hcomp.inter_right hclosed

public lemma mem_exteriorAnnulus_value_lt_one {c₀ z : ℂ} {R t₀ : ℝ}
    (ht₀ : 0 < t₀) (hz : z ∈ exteriorAnnulus c₀ R t₀) :
    value c₀ z < 1 :=
  lt_of_le_of_lt hz.2 (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht₀))

public lemma not_mem_body_of_value_lt_one {c₀ z : ℂ} (hc₀ : c₀ ∈ M)
    (hz : value c₀ z < 1) : z ∉ body c₀ := by
  intro hmem
  rw [(body_iff hc₀).mp hmem] at hz
  exact lt_irrefl 1 hz

public lemma rayMotion_base {c₀ z : ℂ} (hc₀ : c₀ ∈ M) (hz : value c₀ z < 1) :
    rayMotion c₀ c₀ z = z :=
  invert hc₀ (not_mem_body_of_value_lt_one hc₀ hz)

public lemma rayMotion_value {c₀ c z : ℂ} (hz : value c₀ z < (superF 2).p c) :
    value c (rayMotion c₀ c z) = value c₀ z := by
  have h0 : 0 < ‖Julia.coord c₀ z‖ := by rw [coord_norm]; exact value_pos c₀ z
  have hlt : ‖Julia.coord c₀ z‖ < (superF 2).p c := by rw [coord_norm]; exact hz
  rw [rayMotion, external_value_of_ext h0 hlt, coord_norm]

public lemma rayMotion_coord {c₀ c z : ℂ} (hz : value c₀ z < (superF 2).p c) :
    Julia.coord c (rayMotion c₀ c z) = Julia.coord c₀ z := by
  have h0 : 0 < ‖Julia.coord c₀ z‖ := by rw [coord_norm]; exact value_pos c₀ z
  have hlt : ‖Julia.coord c₀ z‖ < (superF 2).p c := by rw [coord_norm]; exact hz
  exact coord_external_of_ext h0 hlt

public lemma rayMotion_path {c₀ c w : ℂ} {t : ℝ} (hc₀ : c₀ ∈ M) (hw : ‖w‖ = 1)
    (ht : 0 < t) :
    rayMotion c₀ c (path c₀ w t) = path c w t := by
  obtain ⟨h0, hlt⟩ := radial_bounds hw ht
  have hcoord : Julia.coord c₀ (path c₀ w t) = (Real.exp (-t) : ℂ) * w := by
    rw [path]
    exact coord_external_of_ext h0 (by rw [critical_height hc₀]; exact hlt)
  rw [rayMotion, hcoord, path]

/-- `rayMotion c₀ c` conjugates `quad c₀` to `quad c` wherever `value c₀ z < (superF 2).p c`. -/
public theorem rayMotion_quad {c₀ c z : ℂ}
    (hz : value c₀ z < (superF 2).p c) :
    quad c (rayMotion c₀ c z) = rayMotion c₀ c (quad c₀ z) := by
  have h0 : 0 < ‖Julia.coord c₀ z‖ := by rw [coord_norm]; exact value_pos c₀ z
  have hlt : ‖Julia.coord c₀ z‖ < (superF 2).p c := by rw [coord_norm]; exact hz
  have hcoord_sq : Julia.coord c₀ (quad c₀ z) = Julia.coord c₀ z ^ 2 := by
    have heq := (superF 2).bottcher_eqn (c := c₀) (z := (z : 𝕊))
    have hq : ((quad c₀ z : ℂ) : 𝕊) = f 2 c₀ (z : 𝕊) := by
      have h1 := f_f'_iter (c := c₀) (d := 2) 1 (z := z)
      simpa [quad, f'] using h1.symm
    rw [Julia.coord, hq, heq]
    rfl
  rw [rayMotion, quad_external_of_ext h0 hlt, rayMotion, hcoord_sq]

/-- Unconditional `HolomorphicMotion` of `exteriorAnnulus c₀ R t₀` over any
parameter disk `ball c₀ δ` on which `exp (-t₀) < (superF 2).p c`. -/
public theorem holomorphicMotion_rayMotion {c₀ : ℂ} {δ t₀ R : ℝ}
    (hc₀ : c₀ ∈ M) (hδ : 0 < δ) (ht₀ : 0 < t₀)
    (hp : ∀ c ∈ ball c₀ δ, Real.exp (-t₀) < (superF 2).p c) :
    HolomorphicMotion c₀ δ (exteriorAnnulus c₀ R t₀) (rayMotion c₀) where
  R_pos := hδ
  base z hz := rayMotion_base hc₀ (mem_exteriorAnnulus_value_lt_one ht₀ hz)
  analytic z hz c hc := by
    have h0 : 0 < ‖Julia.coord c₀ z‖ := by rw [coord_norm]; exact value_pos c₀ z
    have hlt : ‖Julia.coord c₀ z‖ < (superF 2).p c := by
      rw [coord_norm]
      exact lt_of_le_of_lt hz.2 (hp c hc)
    exact external_analyticAt_param h0 hlt
  inj c hc z₁ hz₁ z₂ hz₂ heq := by
    have hlt₁ : value c₀ z₁ < (superF 2).p c := lt_of_le_of_lt hz₁.2 (hp c hc)
    have hlt₂ : value c₀ z₂ < (superF 2).p c := lt_of_le_of_lt hz₂.2 (hp c hc)
    have hcoord : Julia.coord c₀ z₁ = Julia.coord c₀ z₂ := by
      rw [← rayMotion_coord hlt₁, ← rayMotion_coord hlt₂, heq]
    have h1 := rayMotion_base hc₀ (mem_exteriorAnnulus_value_lt_one ht₀ hz₁)
    have h2 := rayMotion_base hc₀ (mem_exteriorAnnulus_value_lt_one ht₀ hz₂)
    rw [← h1, ← h2, rayMotion, rayMotion, hcoord]

/-- Unconditional `BoundedHolomorphicMotion` of `exteriorAnnulus c₀ R t₀` over any
closed parameter disk `closedBall c₀ δ` on which `exp (-t₀) < (superF 2).p c`. -/
public theorem boundedHolomorphicMotion_rayMotion {c₀ : ℂ} {δ t₀ R : ℝ}
    (hc₀ : c₀ ∈ M) (hδ : 0 < δ) (ht₀ : 0 < t₀)
    (hp : ∀ c ∈ closedBall c₀ δ, Real.exp (-t₀) < (superF 2).p c) :
    ∃ B : ℝ, BoundedHolomorphicMotion c₀ δ (exteriorAnnulus c₀ R t₀) B (rayMotion c₀) := by
  have hm : HolomorphicMotion c₀ δ (exteriorAnnulus c₀ R t₀) (rayMotion c₀) :=
    holomorphicMotion_rayMotion hc₀ hδ ht₀ fun c hc ↦ hp c (Metric.ball_subset_closedBall hc)
  have hcomp : IsCompact (closedBall c₀ δ ×ˢ exteriorAnnulus c₀ R t₀) :=
    (isCompact_closedBall c₀ δ).prod (isCompact_exteriorAnnulus c₀ R t₀)
  have hcont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖rayMotion c₀ p.1 p.2‖)
      (closedBall c₀ δ ×ˢ exteriorAnnulus c₀ R t₀) := by
    intro ⟨c, z⟩ ⟨hc, hz⟩
    have h0 : 0 < ‖Julia.coord c₀ z‖ := by rw [coord_norm]; exact value_pos c₀ z
    have hlt : ‖Julia.coord c₀ z‖ < (superF 2).p c := by
      rw [coord_norm]
      exact lt_of_le_of_lt hz.2 (hp c hc)
    have hcoord_cont : ContinuousAt (Julia.coord c₀) z :=
      coord_cont hc₀ (not_mem_body_of_value_lt_one hc₀ (mem_exteriorAnnulus_value_lt_one ht₀ hz))
    have hext_cont : ContinuousAt (fun q : ℂ × ℂ ↦ external q.1 q.2) (c, Julia.coord c₀ z) :=
      external_continuousAt_prod h0 hlt
    have hcoord_snd : ContinuousAt (fun p : ℂ × ℂ ↦ Julia.coord c₀ p.2) (c, z) :=
      ContinuousAt.comp (g := Julia.coord c₀) (f := Prod.snd) hcoord_cont continuousAt_snd
    have hmap_cont : ContinuousAt (fun p : ℂ × ℂ ↦ (p.1, Julia.coord c₀ p.2)) (c, z) :=
      continuousAt_fst.prodMk hcoord_snd
    have hcomp_cont : ContinuousAt (fun p : ℂ × ℂ ↦ rayMotion c₀ p.1 p.2) (c, z) :=
      ContinuousAt.comp (g := fun q : ℂ × ℂ ↦ external q.1 q.2)
        (f := fun p : ℂ × ℂ ↦ (p.1, Julia.coord c₀ p.2)) hext_cont hmap_cont
    exact hcomp_cont.norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hcont).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max B 0, { hm with
    B_nonneg := le_max_right B 0
    bound := fun c hc z hz ↦ ?_ }⟩
  have hmem : ‖rayMotion c₀ c z‖ ∈
      (fun p : ℂ × ℂ ↦ ‖rayMotion c₀ p.1 p.2‖) '' (closedBall c₀ δ ×ˢ exteriorAnnulus c₀ R t₀) :=
    ⟨(c, z), ⟨Metric.ball_subset_closedBall hc, hz⟩, rfl⟩
  have hle : |‖rayMotion c₀ c z‖| ≤ B := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hB hmem
  exact le_trans (le_of_eq (abs_of_nonneg (norm_nonneg _)).symm)
    (le_trans hle (le_max_left B 0))

/-- Around any `c₀ ∈ M` and any `0 < t₀`, `exteriorAnnulus c₀ R t₀` unconditionally
admits a `BoundedHolomorphicMotion` given by `rayMotion c₀`. -/
public theorem exists_boundedHolomorphicMotion_exteriorAnnulus {c₀ : ℂ} (hc₀ : c₀ ∈ M)
    {t₀ R : ℝ} (ht₀ : 0 < t₀) :
    ∃ δ > 0, ∃ B : ℝ, BoundedHolomorphicMotion c₀ δ (exteriorAnnulus c₀ R t₀) B (rayMotion c₀) := by
  have hρ : Real.exp (-t₀) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht₀)
  obtain ⟨δ, hδ, hp⟩ := exists_closedBall_lt_critical_p hc₀ hρ
  obtain ⟨B, hB⟩ := boundedHolomorphicMotion_rayMotion hc₀ hδ ht₀ hp
  exact ⟨δ, hδ, B, hB⟩

/-- `rayMotion c₀ c` maps the equipotential `{z | value c₀ z = exp (-r)}` bijectively
onto `{z | value c z = exp (-r)}` whenever `c₀, c ∈ M` and `r > 0`. -/
public theorem rayMotion_bijOn_equipotential {c₀ c : ℂ} {r : ℝ}
    (hc₀ : c₀ ∈ M) (hc : c ∈ M) (hr : 0 < r) :
    BijOn (rayMotion c₀ c)
      {z : ℂ | value c₀ z = Real.exp (-r)}
      {z : ℂ | value c z = Real.exp (-r)} := by
  have hlt1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change value c (rayMotion c₀ c z) = Real.exp (-r)
    rw [rayMotion_value (by rw [hz, critical_height hc]; exact hlt1), hz]
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := rayMotion_coord (c := c) (by rw [hz₁, critical_height hc]; exact hlt1)
    have h2 := rayMotion_coord (c := c) (by rw [hz₂, critical_height hc]; exact hlt1)
    have hcoord : Julia.coord c₀ z₁ = Julia.coord c₀ z₂ := by rw [← h1, ← h2, heq]
    have hi1 := rayMotion_base hc₀ (by rw [hz₁]; exact hlt1)
    have hi2 := rayMotion_base hc₀ (by rw [hz₂]; exact hlt1)
    rw [← hi1, ← hi2, rayMotion, rayMotion, hcoord]
  · intro w hw
    refine ⟨rayMotion c c₀ w, ?_, ?_⟩
    · change value c₀ (rayMotion c c₀ w) = Real.exp (-r)
      rw [rayMotion_value (by rw [hw, critical_height hc₀]; exact hlt1), hw]
    · have hcoord : Julia.coord c₀ (rayMotion c c₀ w) = Julia.coord c w :=
        rayMotion_coord (by rw [hw, critical_height hc₀]; exact hlt1)
      rw [rayMotion, hcoord]
      exact invert hc (not_mem_body_of_value_lt_one hc (by rw [hw]; exact hlt1))

/-- `rayMotion c₀ c` maps any truncated external ray `path c₀ w '' Icc t₀ R`
bijectively onto `path c w '' Icc t₀ R`. -/
public theorem rayMotion_bijOn_truncatedRay {c₀ c w : ℂ} {t₀ R : ℝ}
    (hc₀ : c₀ ∈ M) (hw : ‖w‖ = 1) (ht₀ : 0 < t₀)
    (hp : Real.exp (-t₀) < (superF 2).p c) :
    BijOn (rayMotion c₀ c) (path c₀ w '' Icc t₀ R) (path c w '' Icc t₀ R) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [rayMotion_path hc₀ hw (lt_of_lt_of_le ht₀ ht.1)]
    exact ⟨t, ht, rfl⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ heq
    have h1 := lt_of_lt_of_le ht₀ ht₁.1
    have h2 := lt_of_lt_of_le ht₀ ht₂.1
    rw [rayMotion_path hc₀ hw h1, rayMotion_path hc₀ hw h2] at heq
    have hv1 : value c (path c w t₁) = Real.exp (-t₁) := by
      rw [path]
      have ⟨h0, _⟩ := radial_bounds hw h1
      have hlt : ‖(Real.exp (-t₁) : ℂ) * w‖ < (superF 2).p c := by
        rw [radial_norm hw]
        exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith [ht₁.1])) hp
      rw [external_value_of_ext h0 hlt, radial_norm hw]
    have hv2 : value c (path c w t₂) = Real.exp (-t₂) := by
      rw [path]
      have ⟨h0, _⟩ := radial_bounds hw h2
      have hlt : ‖(Real.exp (-t₂) : ℂ) * w‖ < (superF 2).p c := by
        rw [radial_norm hw]
        exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith [ht₂.1])) hp
      rw [external_value_of_ext h0 hlt, radial_norm hw]
    have ht_eq : t₁ = t₂ := by
      have hexp : Real.exp (-t₁) = Real.exp (-t₂) := by rw [← hv1, ← hv2, heq]
      linarith [Real.exp_injective hexp]
    rw [ht_eq]
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨path c₀ w t, ⟨t, ht, rfl⟩, rayMotion_path hc₀ hw (lt_of_lt_of_le ht₀ ht.1)⟩

/-- Holonomy of `rayMotion c₀` between parameters `c₁, c₂` coincides with `rayMotion c₁ c₂`. -/
public theorem holonomy_rayMotion {c₀ c₁ c₂ z : ℂ} {δ t₀ R : ℝ}
    (hc₀ : c₀ ∈ M) (hδ : 0 < δ) (ht₀ : 0 < t₀)
    (hp : ∀ c ∈ ball c₀ δ, Real.exp (-t₀) < (superF 2).p c)
    (hc₁ : c₁ ∈ ball c₀ δ) (hz : z ∈ exteriorAnnulus c₀ R t₀) :
    holonomy (rayMotion c₀) (exteriorAnnulus c₀ R t₀) c₁ c₂ (rayMotion c₀ c₁ z) =
      rayMotion c₁ c₂ (rayMotion c₀ c₁ z) := by
  have hm := holomorphicMotion_rayMotion (R := R) hc₀ hδ ht₀ hp
  rw [holonomy_apply hm hc₁ hz]
  have hlt : value c₀ z < (superF 2).p c₁ := lt_of_le_of_lt hz.2 (hp c₁ hc₁)
  rw [rayMotion, rayMotion, rayMotion_coord hlt]

/-! ### Open Yoccoz ray graph and λ-lemma extension to landing points -/

/-- Open Yoccoz ray graph: union of the open external rays `path c w '' Ioc 0 R`
(excluding the landing points `land c w`). -/
@[expose] public def openRayGraph (c : ℂ) (angles : Finset ℂ) (R : ℝ) : Set ℂ :=
  ⋃ w ∈ angles, path c w '' Ioc (0 : ℝ) R

public lemma openRayGraph_subset_yoccozRayGraph (c : ℂ) (angles : Finset ℂ) (R : ℝ) :
    openRayGraph c angles R ⊆ yoccozRayGraph c angles R := by
  intro z hz
  simp only [openRayGraph, mem_iUnion, mem_image, mem_Ioc] at hz
  obtain ⟨w, hw, t, ⟨ht0, htR⟩, rfl⟩ := hz
  simp only [yoccozRayGraph, mem_iUnion]
  exact ⟨w, hw, path_mem_closedRay ht0 htR⟩

/-- Under `Shrinking c`, the closure of the open ray graph `openRayGraph c angles R`
is the full closed Yoccoz ray graph `yoccozRayGraph c angles R` (including all
landing points `land c w`). -/
public theorem closure_openRayGraph_eq_yoccozRayGraph {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (hR : 0 < R) :
    closure (openRayGraph c angles R) = yoccozRayGraph c angles R := by
  apply Subset.antisymm
  · exact closure_minimal (openRayGraph_subset_yoccozRayGraph c angles R)
      (isClosed_yoccozRayGraph h hang R)
  · intro z hz
    simp only [yoccozRayGraph, mem_iUnion] at hz
    obtain ⟨w, hw, t, ⟨ht0, htR⟩, rfl⟩ := hz
    by_cases htle : t ≤ 0
    · simp only [rayCurve, htle, ↓reduceIte]
      have hten : Tendsto (path c w) (𝓝[>] (0 : ℝ)) (𝓝 (land c w)) :=
        Shrinking.approaches h (hang w hw)
      have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), path c w s ∈ openRayGraph c angles R := by
        filter_upwards [Ioc_mem_nhdsGT hR] with s hs
        simp only [openRayGraph, mem_iUnion]
        exact ⟨w, hw, s, hs, rfl⟩
      exact mem_closure_of_tendsto hten hmem
    · have htpos : 0 < t := lt_of_not_ge htle
      simp only [rayCurve, htle, ↓reduceIte]
      exact subset_closure (by
        simp only [openRayGraph, mem_iUnion]
        exact ⟨w, hw, t, ⟨htpos, htR⟩, rfl⟩)

/-- Any uniformly bounded holomorphic motion of `openRayGraph c₀ angles R` over a
parameter disk `ball c₀ δ` extends canonically via the unconditional λ-lemma
(`motionExt`) to a `BoundedHolomorphicMotion` of the full closed Yoccoz ray
graph `yoccozRayGraph c₀ angles R` (including all ray landing points). -/
public theorem boundedHolomorphicMotion_yoccozRayGraph_of_openRayGraph
    {c₀ : ℂ} {angles : Finset ℂ} {δ R B : ℝ} {h : ℂ → ℂ → ℂ}
    (hs : Shrinking c₀) (hang : ∀ w ∈ angles, ‖w‖ = 1) (hR : 0 < R)
    (hm : BoundedHolomorphicMotion c₀ δ (openRayGraph c₀ angles R) B h) :
    BoundedHolomorphicMotion c₀ δ (yoccozRayGraph c₀ angles R) B
      (motionExt (openRayGraph c₀ angles R) h) := by
  rw [← closure_openRayGraph_eq_yoccozRayGraph hs hang hR]
  exact lambda_lemma_boundedMotion hm

end
end MandelbrotArea.Periods.Parapuzzle
