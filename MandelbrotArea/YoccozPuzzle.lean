module

public import MandelbrotArea.ConformalModulus
public import MandelbrotArea.RayLanding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Concrete Yoccoz puzzle pieces for quadratic polynomials `quad c`

Wires the Böttcher potential (`JuliaPotential.lean`), dynamical external rays
(`JuliaRays.lean`), and uniform ray landing (`RayLanding.lean`) into the
abstract puzzle infrastructure of `PuzzleSystem.lean`:

* Equipotential domains `equipotentialDomain c R = {z | exp (-R) < value c z}`,
  proved open, bounded (hence finite planar Lebesgue measure), containing the
  filled Julia set `body c` and `0` for `c ∈ M`, and satisfying the exact
  pullback identity `((quad c)^[n]) ⁻¹' equipotentialDomain c R = equipotentialDomain c (R / 2^n)`.
* Closed external rays `closedRay c w R` (under `Julia.Shrinking c`), proved
  compact and closed, and finite ray graphs `yoccozRayGraph c angles R`,
  proved closed and forward-invariant under `quad c` when `angles` is closed
  under squaring.
* Concrete Yoccoz puzzle cuts `yoccozCut c angles R n` and puzzle pieces
  `yoccozPiece c angles R n z` built from `PuzzleSystem.puzzleCut` and
  `PuzzleSystem.puzzlePiece`, proved open, bounded, finite-measure, nested,
  laminar, countable at each depth, contained in `equipotentialDomain c (R / 2^n)`,
  and mapped by `quad c` from depth `n + 1` into depth `n`, with open first-return
  domains `yoccozReturnDomain` and levelwise continuous first-return maps.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### Equipotential domains for `quad c` -/

/-- Open equipotential domain `{z ∈ ℂ | exp (-R) < value c z}` of potential height `R`. -/
@[expose] public def equipotentialDomain (c : ℂ) (R : ℝ) : Set ℂ :=
  {z : ℂ | Real.exp (-R) < value c z}

public lemma isOpen_equipotentialDomain (c : ℂ) (R : ℝ) :
    IsOpen (equipotentialDomain c R) :=
  isOpen_lt continuous_const (value_cont c)

public lemma isBounded_equipotentialDomain (c : ℂ) (R : ℝ) :
    Bornology.IsBounded (equipotentialDomain c R) :=
  (value_compact c (Real.exp_pos (-R))).isBounded.subset fun _ hz ↦
    show Real.exp (-R) ≤ value c _ from le_of_lt hz

public lemma volume_equipotentialDomain_ne_top (c : ℂ) (R : ℝ) :
    volume (equipotentialDomain c R) ≠ ⊤ :=
  (isBounded_equipotentialDomain c R).measure_lt_top.ne

public lemma equipotentialDomain_mono (c : ℂ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    equipotentialDomain c R₁ ⊆ equipotentialDomain c R₂ := by
  intro z hz
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hz

public lemma body_subset_equipotentialDomain {c : ℂ} (hc : c ∈ M) {R : ℝ} (hR : 0 < R) :
    body c ⊆ equipotentialDomain c R := by
  intro z hz
  change Real.exp (-R) < value c z
  rw [(body_iff hc).mp hz]
  exact Real.exp_lt_one_iff.mpr (by linarith)

public lemma zero_mem_equipotentialDomain {c : ℂ} (hc : c ∈ M) {R : ℝ} (hR : 0 < R) :
    (0 : ℂ) ∈ equipotentialDomain c R :=
  body_subset_equipotentialDomain hc hR (origin hc)

/-- Exact pullback of equipotential domains under `quad c`:
`quad c z ∈ equipotentialDomain c R ↔ z ∈ equipotentialDomain c (R / 2)`. -/
public theorem preimage_quad_equipotentialDomain (c : ℂ) (R : ℝ) :
    quad c ⁻¹' equipotentialDomain c R = equipotentialDomain c (R / 2) := by
  ext z
  simp only [mem_preimage, equipotentialDomain, mem_ofPred_eq]
  have hv : value c (quad c z) = (value c z) ^ 2 := by
    have h1 := value_iter c z 1
    simpa [point] using h1
  rw [hv]
  have hpos1 : 0 ≤ Real.exp (-(R / 2)) := (Real.exp_pos _).le
  have hpos2 : 0 ≤ value c z := (value_pos c z).le
  have hexp : Real.exp (-R) = (Real.exp (-(R / 2))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  exact sq_lt_sq₀ hpos1 hpos2

/-- Exact pullback of equipotential domains under `(quad c)^[n]`:
`((quad c)^[n]) ⁻¹' equipotentialDomain c R = equipotentialDomain c (R / 2 ^ n)`. -/
public theorem preimage_quad_iter_equipotentialDomain (c : ℂ) (R : ℝ) (n : ℕ) :
    (quad c)^[n] ⁻¹' equipotentialDomain c R = equipotentialDomain c (R / 2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, Set.preimage_comp, ih, preimage_quad_equipotentialDomain]
    congr 1
    rw [div_div, pow_succ]

public lemma continuous_quad (c : ℂ) : Continuous (quad c) := by
  unfold quad
  fun_prop

/-! ### Closed external rays and finite Yoccoz ray graphs -/

/-- Parameterized external ray extended to `t = 0` by its landing point `land c w`. -/
@[expose] public def rayCurve (c w : ℂ) (t : ℝ) : ℂ :=
  if t ≤ 0 then land c w else path c w t

/-- Closed external ray segment from its landing point `land c w` up to potential `R`. -/
@[expose] public def closedRay (c w : ℂ) (R : ℝ) : Set ℂ :=
  rayCurve c w '' Icc (0 : ℝ) R

public lemma land_mem_closedRay {c w : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    land c w ∈ closedRay c w R :=
  ⟨0, ⟨le_rfl, hR⟩, by simp [rayCurve]⟩

public lemma path_mem_closedRay {c w : ℂ} {R t : ℝ} (ht0 : 0 < t) (htR : t ≤ R) :
    path c w t ∈ closedRay c w R :=
  ⟨t, ⟨ht0.le, htR⟩, by simp [rayCurve, not_le.mpr ht0]⟩

/-- Under `Julia.Shrinking c`, the extended external ray `rayCurve c w` is continuous on `[0, R]`. -/
public theorem continuousOn_rayCurve {c w : ℂ} (h : Shrinking c) (hw : ‖w‖ = 1) (R : ℝ) :
    ContinuousOn (rayCurve c w) (Icc (0 : ℝ) R) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    have hlim : Tendsto (path c w) (𝓝[>] (0 : ℝ)) (𝓝 (land c w)) :=
      Shrinking.approaches h hw
    rw [ContinuousWithinAt]
    simp only [rayCurve, le_refl, ↓reduceIte]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ, hδ, hdist⟩ := hlim ε hε
    refine ⟨δ, hδ, fun s hs hsd ↦ ?_⟩
    by_cases hs0 : s ≤ 0
    · simp [rayCurve, hs0, hε]
    · have hspos : 0 < s := lt_of_not_ge hs0
      simp only [rayCurve, hs0, ↓reduceIte]
      exact hdist hspos hsd
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hcont : ContinuousAt (path c w) t :=
      (path_cont h.mem hw htpos).comp (continuous_const.prodMk continuous_id).continuousAt
    have heq : rayCurve c w =ᶠ[𝓝 t] path c w := by
      filter_upwards [Ioi_mem_nhds htpos] with s hs
      simp [rayCurve, not_le.mpr hs]
    exact (hcont.congr heq.symm).continuousWithinAt

public theorem isCompact_closedRay {c w : ℂ} (h : Shrinking c) (hw : ‖w‖ = 1) (R : ℝ) :
    IsCompact (closedRay c w R) :=
  isCompact_Icc.image_of_continuousOn (continuousOn_rayCurve h hw R)

public theorem isClosed_closedRay {c w : ℂ} (h : Shrinking c) (hw : ‖w‖ = 1) (R : ℝ) :
    IsClosed (closedRay c w R) :=
  (isCompact_closedRay h hw R).isClosed

/-- Finite union of closed external rays at angles `w ∈ angles` up to potential `R`. -/
@[expose] public def yoccozRayGraph (c : ℂ) (angles : Finset ℂ) (R : ℝ) : Set ℂ :=
  ⋃ w ∈ angles, closedRay c w R

public theorem isClosed_yoccozRayGraph {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) :
    IsClosed (yoccozRayGraph c angles R) :=
  angles.finite_toSet.isClosed_biUnion fun w hw ↦ isClosed_closedRay h (hang w hw) R

/-- Forward invariance of a squaring-closed ray graph under `quad c`:
`quad c` maps `yoccozRayGraph c angles (R / 2)` into `yoccozRayGraph c angles R`. -/
public theorem mapsTo_quad_yoccozRayGraph {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) :
    MapsTo (quad c) (yoccozRayGraph c angles (R / 2)) (yoccozRayGraph c angles R) := by
  intro z hz
  simp only [yoccozRayGraph, mem_iUnion] at hz ⊢
  obtain ⟨w, hw, t, ⟨ht0, htR⟩, rfl⟩ := hz
  refine ⟨w ^ 2, hsq w hw, ?_⟩
  by_cases htle : t ≤ 0
  · simp only [rayCurve, htle, ↓reduceIte]
    have hiter := Shrinking.land_iter h (hang w hw) 1
    have hq : quad c (land c w) = land c (w ^ 2) := by
      simpa [point] using hiter
    rw [hq]
    exact land_mem_closedRay (by linarith)
  · have htpos : 0 < t := lt_of_not_ge htle
    simp only [rayCurve, htle, ↓reduceIte]
    have hiter := path_iter h.mem (hang w hw) htpos 1
    have hq : quad c (path c w t) = path c (w ^ 2) (2 * t) := by
      simpa [point] using hiter
    rw [hq]
    exact path_mem_closedRay (by linarith) (by linarith)

/-! ### Concrete Yoccoz puzzle barrier, cuts, and pieces -/

/-- Closed Yoccoz puzzle barrier: the finite ray graph together with the exterior
`{z | value c z ≤ exp (-R)}` of the equipotential domain. Including the exterior
ensures that every depth-`(n + 1)` piece is automatically mapped by `quad c` into
`equipotentialDomain c R`. -/
@[expose] public def yoccozBarrier (c : ℂ) (angles : Finset ℂ) (R : ℝ) : Set ℂ :=
  yoccozRayGraph c angles R ∪ {z : ℂ | value c z ≤ Real.exp (-R)}

public theorem isClosed_yoccozBarrier {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) :
    IsClosed (yoccozBarrier c angles R) :=
  (isClosed_yoccozRayGraph h hang R).union (isClosed_le (value_cont c) continuous_const)

/-- Depth-`n` Yoccoz puzzle cut domain for `quad c`. -/
@[expose] public def yoccozCut (c : ℂ) (angles : Finset ℂ) (R : ℝ) (n : ℕ) : Set ℂ :=
  puzzleCut (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) n

/-- Depth-`n` Yoccoz puzzle piece containing `z` (connected component of `yoccozCut`). -/
@[expose] public def yoccozPiece (c : ℂ) (angles : Finset ℂ) (R : ℝ) (n : ℕ) (z : ℂ) : Set ℂ :=
  puzzlePiece (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) n z

public lemma isOpen_yoccozPiece {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) (n : ℕ) (z : ℂ) :
    IsOpen (yoccozPiece c angles R n z) :=
  isOpen_puzzlePiece n z (continuous_quad c) (isOpen_equipotentialDomain c R)
    (isClosed_yoccozBarrier h hang R)

public lemma yoccozPiece_subset_equipotentialDomain (c : ℂ) (angles : Finset ℂ) (R : ℝ)
    (n : ℕ) (z : ℂ) :
    yoccozPiece c angles R n z ⊆ equipotentialDomain c R :=
  (puzzlePiece_subset_cut _ _ _ n z).trans (puzzleCut_subset _ _ _ n)

public lemma isBounded_yoccozPiece (c : ℂ) (angles : Finset ℂ) (R : ℝ) (n : ℕ) (z : ℂ) :
    Bornology.IsBounded (yoccozPiece c angles R n z) :=
  (isBounded_equipotentialDomain c R).subset (yoccozPiece_subset_equipotentialDomain c angles R n z)

public lemma volume_yoccozPiece_ne_top (c : ℂ) (angles : Finset ℂ) (R : ℝ) (n : ℕ) (z : ℂ) :
    volume (yoccozPiece c angles R n z) ≠ ⊤ :=
  (isBounded_yoccozPiece c angles R n z).measure_lt_top.ne

/-- Every depth-`n` Yoccoz puzzle piece lies inside the shrunk equipotential domain
`equipotentialDomain c (R / 2 ^ n)`. -/
public theorem yoccozPiece_subset_equipotential_pow (c : ℂ) (angles : Finset ℂ) (R : ℝ)
    (n : ℕ) (z : ℂ) :
    yoccozPiece c angles R n z ⊆ equipotentialDomain c (R / 2 ^ n) := by
  intro y hy
  have hycut := puzzlePiece_subset_cut _ _ _ n z hy
  have hnot := hycut.2
  simp only [mem_iUnion, Finset.mem_range, mem_preimage, not_exists] at hnot
  have hnotin : (quad c)^[n] y ∉ yoccozBarrier c angles R := hnot n (Nat.lt_succ_self n)
  have hval : Real.exp (-R) < value c ((quad c)^[n] y) := by
    by_contra hle
    exact hnotin (Or.inr (not_lt.mp hle))
  rw [← preimage_quad_iter_equipotentialDomain]
  exact hval

public lemma yoccozPiece_nested (c : ℂ) (angles : Finset ℂ) (R : ℝ) {m n : ℕ}
    (hmn : m ≤ n) (z : ℂ) :
    yoccozPiece c angles R n z ⊆ yoccozPiece c angles R m z :=
  puzzlePiece_antitone (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) hmn

public lemma yoccozPiece_laminar (c : ℂ) (angles : Finset ℂ) (R : ℝ) (n : ℕ) (x y : ℂ) :
    yoccozPiece c angles R n x = yoccozPiece c angles R n y ∨
      Disjoint (yoccozPiece c angles R n x) (yoccozPiece c angles R n y) :=
  puzzlePiece_laminar (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) n x y

public theorem countable_yoccozPieces {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) (n : ℕ) :
    (yoccozPiece c angles R n '' yoccozCut c angles R n).Countable :=
  countable_puzzlePieces n (continuous_quad c) (isOpen_equipotentialDomain c R)
    (isClosed_yoccozBarrier h hang R)

/-- `quad c` maps every depth-`(n + 1)` Yoccoz puzzle piece into the depth-`n`
Yoccoz puzzle piece of its image. -/
public theorem mapsTo_quad_yoccozPiece {c : ℂ} {angles : Finset ℂ} {R : ℝ} {n : ℕ} {z : ℂ}
    (hz : z ∈ yoccozCut c angles R (n + 1)) :
    MapsTo (quad c) (yoccozPiece c angles R (n + 1) z) (yoccozPiece c angles R n (quad c z)) := by
  refine mapsTo_puzzlePiece (continuous_quad c) hz ?_
  intro y hy
  have hycut := puzzlePiece_subset_cut _ _ _ (n + 1) z hy
  have hnot := hycut.2
  simp only [mem_iUnion, Finset.mem_range, mem_preimage, not_exists] at hnot
  have h1 : quad c y ∉ yoccozBarrier c angles R := by
    have := hnot 1 (by omega)
    simpa using this
  by_contra hnotU
  exact h1 (Or.inr (show value c (quad c y) ≤ Real.exp (-R) from not_lt.mp hnotU))

/-- Iterated mapping: `(quad c)^[k]` maps a depth-`n` Yoccoz puzzle piece into
the depth-`(n - k)` Yoccoz puzzle piece of `(quad c)^[k] z` for all `k ≤ n`. -/
public theorem mapsTo_quad_iter_yoccozPiece {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    {n k : ℕ} (hk : k ≤ n) {z : ℂ} (hz : z ∈ yoccozCut c angles R n) :
    MapsTo ((quad c)^[k]) (yoccozPiece c angles R n z)
      (yoccozPiece c angles R (n - k) ((quad c)^[k] z)) := by
  induction k generalizing n z with
  | zero =>
    simp [MapsTo]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hstep := mapsTo_quad_yoccozPiece hz
    have hqz : quad c z ∈ yoccozCut c angles R m :=
      puzzlePiece_subset_cut _ _ _ m (quad c z) (hstep (mem_puzzlePiece_self hz))
    have hrest := ih (n := m) (by omega) hqz
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub]
    intro y hy
    rw [Function.iterate_succ_apply]
    exact hrest (hstep hy)

/-! ### First-return maps on Yoccoz puzzle pieces -/

/-- First-return domain of `quad c` to a depth-`n` Yoccoz puzzle piece. -/
@[expose] public def yoccozReturnDomain (c : ℂ) (angles : Finset ℂ) (R : ℝ) (n : ℕ) (z : ℂ) :
    Set ℂ :=
  returnDomain (quad c) (yoccozPiece c angles R n z)

/-- First-return map of `quad c` to a depth-`n` Yoccoz puzzle piece. -/
@[expose] public def yoccozFirstReturn (c : ℂ) (angles : Finset ℂ) (R : ℝ) (n : ℕ) (z : ℂ) :
    ℂ → ℂ :=
  firstReturn (quad c) (yoccozPiece c angles R n z)

public lemma isOpen_yoccozReturnDomain {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) (n : ℕ) (z : ℂ) :
    IsOpen (yoccozReturnDomain c angles R n z) :=
  isOpen_returnDomain (continuous_quad c) (isOpen_yoccozPiece h hang R n z)

public lemma continuousOn_yoccozFirstReturn_level (c : ℂ) (angles : Finset ℂ) (R : ℝ)
    (n : ℕ) (z : ℂ) (k : ℕ) :
    ContinuousOn (yoccozFirstReturn c angles R n z)
      (returnLevel (quad c) (yoccozPiece c angles R n z) k) :=
  continuousOn_firstReturn_level (continuous_quad c)

/-! ### Corollary for finite-critical-orbit parameters (`RayLanding`) -/

public lemma isOpen_yoccozPiece_of_finiteCritical {c : ℂ} {angles : Finset ℂ}
    (hc : ReturnJet.finiteCritical c) (he : c ∉ centers)
    (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) (n : ℕ) (z : ℂ) :
    IsOpen (yoccozPiece c angles R n z) :=
  isOpen_yoccozPiece (finite_shrinking hc he) hang R n z

public lemma countable_yoccozPieces_of_finiteCritical {c : ℂ} {angles : Finset ℂ}
    (hc : ReturnJet.finiteCritical c) (he : c ∉ centers)
    (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) (n : ℕ) :
    (yoccozPiece c angles R n '' yoccozCut c angles R n).Countable :=
  countable_yoccozPieces (finite_shrinking hc he) hang R n

end
end MandelbrotArea.Periods.Parapuzzle
