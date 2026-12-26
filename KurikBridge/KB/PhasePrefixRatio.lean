module

public import MLC.StrB

/-!
# Transferring diameter comparisons on compact sets

A relative distance bound is used in both directions. The constants may
depend on the compact set and the requested ratio. For a fixed hybrid
map, a global quasiconformal map and an injective holomorphic map supply
these bounds.
-/

@[expose] public section
noncomputable section

open Set Function Metric Filter Topology MeasureTheory MLC
open scoped Classical

namespace MandelbrotArea.Kurik.Rate.Prefix

/-- A comparison of triples in two coordinates, with a fixed input ratio. -/
def Bound (S : Set ℂ) (u v : ℂ → ℂ) (C L : ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S,
    ‖u a - u z‖ ≤ C * ‖u b - u z‖ → ‖v a - v z‖ ≤ L * ‖v b - v z‖

def Ratios (S : Set ℂ) (u v : ℂ → ℂ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ L : ℝ, 0 < L ∧ Bound S u v C L

structure Compare (S : Set ℂ) (g : ℂ → ℂ) : Prop where
  push : Ratios S id g
  pull : Ratios S g id

variable {S T : Set ℂ} {u v w g : ℂ → ℂ}

/-- A finite choice of charts costs only one uniform constant. -/
lemma finite_bound {ι : Type} [Finite ι] {R : ι → ℝ → Prop}
    (hex : ∀ i, ∃ c, 0 < c ∧ R i c)
    (hm : ∀ i c d, c ≤ d → R i c → R i d) :
    ∃ c, 0 < c ∧ ∀ i, R i c := by
  choose c _ hc using hex
  obtain ⟨d, hd⟩ := (finite_range c).bddAbove
  exact ⟨max 1 d, lt_of_lt_of_le one_pos (le_max_left _ _),
    fun i => hm i _ _ ((hd (mem_range_self i)).trans (le_max_right _ _)) (hc i)⟩

lemma Bound.mono {C L L' : ℝ} (h : Bound S u v C L) (hle : L ≤ L') :
    Bound S u v C L' := fun a ha b hb z hz h1 =>
  (h a ha b hb z hz h1).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

lemma Ratios.trans (h : Ratios S u v) (k : Ratios S v w) : Ratios S u w := by
  intro C hC
  obtain ⟨D, hD, hd⟩ := h C hC
  obtain ⟨L, hL, hl⟩ := k D hD
  exact ⟨L, hL, fun a ha b hb z hz hh => hl a ha b hb z hz (hd a ha b hb z hz hh)⟩

lemma Ratios.pre (h : Ratios T u v) (hg : MapsTo g S T) : Ratios S (u ∘ g) (v ∘ g) := by
  intro C hC
  obtain ⟨L, hL, hl⟩ := h C hC
  exact ⟨L, hL, fun a ha b hb z hz => hl _ (hg ha) _ (hg hb) _ (hg hz)⟩

lemma Ratios.congr {u' v' : ℂ → ℂ} (h : Ratios S u v)
    (e : EqOn u' u S) (d : EqOn v' v S) : Ratios S u' v' := by
  intro C hC
  obtain ⟨L, hL, hl⟩ := h C hC
  refine ⟨L, hL, fun a ha b hb z hz => ?_⟩
  rw [e ha, e hb, e hz, d ha, d hb, d hz]
  exact hl a ha b hb z hz

lemma Compare.comp (h : Compare S u) (k : Compare T v) (hm : MapsTo u S T) :
    Compare S (v ∘ u) := ⟨h.push.trans (k.push.pre hm), (k.pull.pre hm).trans h.pull⟩

lemma Compare.congr (h : Compare S u) (e : EqOn g u S) : Compare S g :=
  ⟨h.push.congr (fun _ _ => rfl) e, h.pull.congr e (fun _ _ => rfl)⟩

lemma ratios_of_bounds {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hu : ∀ z ∈ S, ∀ w ∈ S, ‖v z - v w‖ ≤ A * ‖u z - u w‖)
    (hv : ∀ z ∈ S, ∀ w ∈ S, ‖u z - u w‖ ≤ B * ‖v z - v w‖) :
    Ratios S u v := by
  intro C hC
  refine ⟨A * C * B, by positivity, fun a h₁ b h₂ z h₃ h => ?_⟩
  calc
    _ ≤ A * ‖u a - u z‖ := hu a h₁ z h₃
    _ ≤ A * (C * ‖u b - u z‖) := by gcongr
    _ ≤ A * (C * (B * ‖v b - v z‖)) := by gcongr; exact hv b h₂ z h₃
    _ = _ := by ring

lemma hol_lip (hT : IsOpen T) (hg : DifferentiableOn ℂ g T) (hS : IsCompact S) (hs : S ⊆ T) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ∈ S, ∀ w ∈ S, ‖g z - g w‖ ≤ A * ‖z - w‖ := by
  have loc : LocallyLipschitzOn S g := by
    intro z hz
    obtain ⟨A, R, hR, hA⟩ :=
      (hg.analyticAt (hT.mem_nhds (hs hz))).hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨A, R, mem_nhdsWithin_of_mem_nhds hR, hA⟩
  obtain ⟨A, hA⟩ := loc.exists_lipschitzOnWith_of_compact hS
  refine ⟨max 1 A, lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (hA.dist_le_mul _ hz _ hw).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

lemma compare_hol (hT : IsOpen T) (hg : DifferentiableOn ℂ g T) (hi : InjOn g T)
    (hS : IsCompact S) (hs : S ⊆ T) : Compare S g := by
  obtain ⟨a, ha, h₁⟩ := hol_lip hT hg hS hs
  obtain ⟨hb, hd⟩ := Two.inv_holo hT hg hi
  have hopen := IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hT hg.continuousOn hi rfl
  obtain ⟨b, hb0, h₂⟩ := hol_lip hopen hd
    (hS.image_of_continuousOn (hg.continuousOn.mono hs)) (image_mono hs)
  have he : ∀ z ∈ S, invFunOn g T (g z) = z := fun z hz =>
    hi (hb _ (mem_image_of_mem g (hs hz))).1 (hs hz) (hb _ (mem_image_of_mem g (hs hz))).2
  have h₃ : ∀ z ∈ S, ∀ w ∈ S, ‖z - w‖ ≤ b * ‖g z - g w‖ := by
    intro z hz w hw
    have h := h₂ _ (mem_image_of_mem g hz) _ (mem_image_of_mem g hw)
    rwa [he z hz, he w hw] at h
  exact ⟨ratios_of_bounds ha hb0 h₁ h₃, ratios_of_bounds hb0 ha h₃ h₁⟩

lemma wq_ratios {A : ℝ} (ha : 1 ≤ A) (hg : BersR.WQ g A) : Ratios S id g := by
  intro C _
  have ha0 := lt_of_lt_of_le one_pos ha
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨A ^ (n + 1), by positivity, fun a _ b _ z _ h => ?_⟩
  change ‖a - z‖ ≤ C * ‖b - z‖ at h
  rcases eq_or_ne b z with rfl | hne
  · have e : a = b := sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using h))
    simp [e]
  · exact hg.pow ha0.le n a b z hne (h.trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)))

lemma compare_qc {D : ℂ ≃ₜ ℂ} {K : ℝ} (hK : 1 ≤ K) (hD : NoWanderingDomains.IsQCGeometric D K) :
    Compare S D := by
  obtain ⟨A, ha, h⟩ := Mr.wq_of_geometric hK
  have hinv : Ratios univ id D.symm := wq_ratios ha (h _ (Str.symm_geometric hD))
  refine ⟨wq_ratios ha (h _ hD), ?_⟩
  exact (hinv.pre (mapsTo_univ D S)).congr (fun _ _ => rfl) (fun z _ => (D.symm_apply_apply z).symm)

theorem compare_hybrid {N : Set ℂ} {H : ℝ} (Q : Gehr.MQc N g H)
    (ori : ∀ᵐ z, z ∈ N → 0 < (fderiv ℝ g z).det) (hS : IsCompact S) (hs : S ⊆ N) :
    Compare S g := by
  obtain ⟨b, D, φ, hD, hφ, hi, he⟩ := Str.factor Q ori
  have h := compare_hol (D.isOpenMap _ Q.isOpen) hφ hi (hS.image D.continuous) (image_mono hs)
  exact ((compare_qc b.one_le_K (Str.geometric hD)).comp h
    (mapsTo_image D S)).congr (fun z hz => he z (hs hz))

end MandelbrotArea.Kurik.Rate.Prefix
