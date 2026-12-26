module

public import KB.RateLimit
public import KB.PhaseAddressScale

/-!
# Uniform chain bounds in every rescaling of the postcritical set

Stop on the first phase through the starting point whose diameter is at
most the desired physical scale. Its parent has larger diameter, so a short
jump cannot leave the stopped phase. This uses the full infinite partition
even when the chain is confined to a finite subset of the orbit.
-/

@[expose] public section
noncomputable section

open Set Function Metric
open scoped Classical

namespace MandelbrotArea.Kurik.Rate

theorem UniformDustChains.mono {E F : ℕ → Set ℂ} (h : UniformDustChains E)
    (hs : ∀ n, F n ⊆ E n) : UniformDustChains F := by
  intro s hp
  obtain ⟨r, hr, hb⟩ := h s hp
  refine ⟨r, hr, fun n u hu v hv hc => hb n u (hs n hu) v (hs n hv) ?_⟩
  exact Relation.ReflTransGen.mono
    (fun _ _ hh => ⟨hs n hh.1, hs n hh.2.1, hh.2.2⟩) _ _ hc

namespace Phases

variable {c : ℂ} (P : Phases c)

include P

/-- The first phase of diameter at most `s` around a point of the
postcritical set traps every postcritical jump shorter than `δ s / A`. -/
theorem exists_chain_phase {a : ℂ} (ha : a ∈ closure (range (x c))) {s : ℝ} (hs : 0 < s) :
    ∃ n i, a ∈ P.X n i ∧ diam (P.X n i) ≤ s ∧
      ∀ u ∈ P.X n i, ∀ v ∈ closure (range (x c)),
        dist u v < P.δ / P.A * s → v ∈ P.X n i := by
  have hex : ∃ n i, a ∈ P.X n i ∧ diam (P.X n i) ≤ s := by
    obtain ⟨n, hn⟩ := P.exists_small_phase hs
    obtain ⟨i, hi⟩ := P.post_mem_phase ha n
    exact ⟨n, i, hi, (hn i).le⟩
  obtain ⟨i, hi, hle⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, i, hi, hle, ?_⟩
  intro u hu v hv hjump
  obtain ⟨j, hj⟩ := P.post_mem_phase hv (Nat.find hex)
  by_cases hij : i ≡ j [MOD P.p (Nat.find hex)]
  · rwa [P.congr _ _ _ hij]
  cases h : Nat.find hex with
  | zero =>
    exact False.elim (hij (by rw [h, P.start]; exact Nat.modEq_one))
  | succ n =>
    rw [h] at hu hj hij hi
    have hbig : s < diam (P.X n i) := by
      apply lt_of_not_ge
      intro hle'
      exact Nat.find_min hex (show n < Nat.find hex by rw [h]; omega)
        ⟨i, P.sub n i hi, hle'⟩
    have hsep := P.child_sep hu hj hij
    rw [← dist_eq_norm] at hsep
    exact False.elim (hjump.not_ge ((mul_le_mul_of_nonneg_left hbig.le
      (div_nonneg P.pos.le (zero_le_one.trans P.one))).trans hsep))

/-- Any subsets carried into the postcritical set by similarities have
the same uniform jump rule, independent of the scale factors. -/
theorem uniformDustChains {E : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hm : ∀ n, MapsTo (F n) (E n) (closure (range (x c))))
    (hscale : ∀ n u v, dist (F n u) (F n v) = d n * dist u v) :
    UniformDustChains E := by
  intro s hs
  refine ⟨P.δ / P.A * s, mul_pos (div_pos P.pos (zero_lt_one.trans_le P.one)) hs, ?_⟩
  intro n u hu v hv hchain
  obtain ⟨k, i, hcu, hsmall, htrap⟩ := P.exists_chain_phase (hm n hu) (mul_pos (hd n) hs)
  have hcv : F n v ∈ P.X k i := by
    clear hv
    induction hchain with
    | refl => exact hcu
    | @tail b e _ hbe ih =>
      apply htrap _ ih _ (hm n hbe.2.1)
      rw [hscale, mul_left_comm]
      exact mul_lt_mul_of_pos_left hbe.2.2 (hd n)
  have hh := (dist_le_diam_of_mem (P.compact k i).isBounded hcu hcv).trans hsmall
  rw [hscale] at hh
  exact (mul_le_mul_iff_right₀ (hd n)).mp hh

/-- The normalized finite pole sets of the selected observers. -/
theorem observer_uniformDustChains {N : ℕ → ℕ} {z : ℕ → ℂ}
    (hd : ∀ n, 0 < infDist (z n) (marks c (N n))) :
    UniformDustChains (fun n => observerMarks (marks c (N n)) (z n)) := by
  apply P.uniformDustChains (F := fun n => observerMap (marks c (N n)) (z n)) hd
  · intro n w hw
    obtain ⟨i, hi⟩ : observerMap (marks c (N n)) (z n) w ∈ marks c (N n) := hw
    exact subset_closure ⟨i.val, hi⟩
  · intro n u v
    rw [observerMap, observerMap, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (hd n).le, dist_eq_norm]

/-- This includes central rescalings of the entire postcritical set, or
of an arbitrary selection of critical values. -/
theorem scaled_uniformDustChains {E : ℕ → Set ℂ} {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hm : ∀ n, E n ⊆ closure (range (x c))) :
    UniformDustChains (fun n => (fun w : ℂ => w / (d n : ℂ)) '' E n) := by
  apply P.uniformDustChains (F := fun n w => d n • w) hd
  · rintro n _ ⟨w, hw, rfl⟩
    change d n • (w / (d n : ℂ)) ∈ closure (range (x c))
    rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hd n).ne')]
    exact hm n hw
  · intro n u v
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (hd n).le, dist_eq_norm]

theorem scaledPost_uniformDustChains (N : ℕ → ℕ) :
    UniformDustChains (P.scaledPost ∘ N) :=
  P.scaled_uniformDustChains (E := fun _ => closure (range (x c))) (d := fun n => diam (P.X (N n) 0))
    (fun n => P.size (N n) 0) (fun _ => Subset.rfl)

theorem scaledPost_limit_dustChains {N : ℕ → ℕ} {A : Set ℂ}
    (h : MarkLimit (P.scaledPost ∘ N) A) : DustChains A :=
  h.dustChains (fun i => ⟨0, P.scaledPost_zero (N i)⟩)
    (fun i => (P.scaledPost_compact (N i)).isClosed) (P.scaledPost_uniformDustChains N)

end Phases

end MandelbrotArea.Kurik.Rate
