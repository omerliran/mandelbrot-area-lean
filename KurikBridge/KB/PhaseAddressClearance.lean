module

public import KB.PhaseAddressBounds
public import KB.PhaseInverseNest

/-!
# Uniform separation of the reflected postcritical set

For a nonzero postcritical point, take the last central phase containing
it. A fixed further depth separates it from every point close to its
negative. The images are then separated in phase one. The quadratic
identity converts this back to a lower bound proportional to the norm
of the original point, independently of its address.
-/

@[expose] public section
noncomputable section

open Set Function Metric

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

/-- Every limit of critical marks retains a phase at each order. -/
theorem post_mem_phase {a : ℂ} (ha : a ∈ closure (range (x c))) (n : ℕ) :
    ∃ i, a ∈ P.X n i := by
  have hsub : range (x c) ⊆ ⋃ i : Fin (P.p n), P.X n i.val := by
    rintro _ ⟨i, rfl⟩
    refine mem_iUnion.mpr ⟨⟨i % P.p n, Nat.mod_lt i (P.inv_period_pos n)⟩, ?_⟩
    change x c i ∈ P.X n (i % P.p n)
    rw [P.congr n (i % P.p n) i (Nat.mod_mod _ _)]
    exact P.mem _ _
  have hcl := closure_minimal hsub (isClosed_iUnion_of_finite
    (fun i : Fin (P.p n) => (P.compact n i.val).isClosed))
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcl ha)
  exact ⟨i.val, hi⟩

/-- At its last central level, a mark has size comparable to the diameter. -/
theorem post_central_scale {a : ℂ} (ha : a ∈ closure (range (x c))) (ha0 : a ≠ 0) :
    ∃ n, a ∈ P.X n 0 ∧ P.δ / P.A * diam (P.X n 0) ≤ ‖a‖ := by
  classical
  have hstart : a ∈ P.X 0 0 := by
    obtain ⟨i, hi⟩ := P.post_mem_phase ha 0
    rwa [← P.congr 0 i 0 (by simp [P.start, Nat.mod_one])]
  have hout : ∃ n, a ∉ P.X n 0 := by
    obtain ⟨n, hn⟩ := P.exists_small_phase (norm_pos_iff.mpr ha0)
    refine ⟨n, fun h => (hn 0).not_ge ?_⟩
    rw [← dist_zero_right a]
    exact dist_le_diam_of_mem (P.compact _ _).isBounded h (P.mem n 0)
  have hlast := Nat.find_spec hout
  cases he : Nat.find hout with
  | zero => exact False.elim (hlast (by rwa [he]))
  | succ n =>
    rw [he] at hlast
    have hc := not_not.mp (Nat.find_min hout (show n < Nat.find hout by rw [he]; omega))
    obtain ⟨i, hi⟩ := P.post_mem_phase ha (n+1)
    have hne : ¬ 0 ≡ i [MOD P.p (n+1)] := fun h => hlast (by rwa [P.congr _ _ _ h])
    have hz : (0 : ℂ) ∈ P.X (n+1) 0 := P.mem _ 0
    exact ⟨n, hc, by simpa only [zero_sub, norm_neg] using P.child_sep hz hi hne⟩

/-- Enough refinement to make the chosen descendant smaller than the mark. -/
def reflectionDepth : ℕ :=
  (exists_pow_lt_of_lt_one (div_pos P.pos (zero_lt_one.trans_le P.one))
    (show (1 / 2 : ℝ) < 1 by norm_num)).choose * P.h

def reflectionFactor : ℝ := min 1 (P.δ / (3 * P.A ^ P.reflectionDepth))

theorem reflectionFactor_pos : 0 < P.reflectionFactor := by
  have hd := P.pos
  have hA := zero_lt_one.trans_le P.one
  exact lt_min zero_lt_one (by positivity)

private theorem reflected_phase_split {a z : ℂ} {m i j : ℕ}
    (ha : a ∈ P.X m 0) (hscale : P.δ / P.A * diam (P.X m 0) ≤ ‖a‖)
    (hai : a ∈ P.X (m + P.reflectionDepth) i) (hzj : z ∈ P.X (m + P.reflectionDepth) j)
    (hfar : ‖a‖ ≤ dist a z) : ¬ i ≡ j [MOD P.p (m + P.reflectionDepth)] := by
  intro h
  rw [← P.congr _ _ _ h] at hzj
  have hi : P.X m i = P.X m 0 :=
    P.congr _ _ _ (P.same_residue_of_mem (P.inv_phase_sub (Nat.le_add_right _ _) _ hai) ha)
  have hd := exists_pow_lt_of_lt_one (div_pos P.pos (zero_lt_one.trans_le P.one))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hsmall := P.phase_decay_pow m hd.choose i
  rw [hi] at hsmall
  have hdist := dist_le_diam_of_mem (P.compact _ _).isBounded hai hzj
  exact (mul_lt_mul_of_pos_right hd.choose_spec (P.size m 0)).not_ge
    (hscale.trans (hfar.trans (hdist.trans hsmall)))

private theorem reflected_image_lower {a z : ℂ} {m l i j : ℕ}
    (ha : a ∈ P.X m 0) (hai : a ∈ P.X (m+l) i) (hzj : z ∈ P.X (m+l) j)
    (hij : ¬ i ≡ j [MOD P.p (m+l)]) :
    P.δ * ‖a‖ ^ 2 ≤ P.A ^ l * dist (MLC.f c a) (MLC.f c z) := by
  have hf : MLC.f c a ∈ P.X m 1 := P.inv_phase_map ha 1
  have hfi : MLC.f c a ∈ P.X (m+l) (i+1) := P.inv_phase_map hai 1
  have hfj : MLC.f c z ∈ P.X (m+l) (j+1) := P.inv_phase_map hzj 1
  have hz : (0 : ℂ) ∈ P.X m 0 := P.mem _ 0
  have hf0 : MLC.f c 0 ∈ P.X m 1 := P.inv_phase_map hz 1
  have hs := dist_le_diam_of_mem (P.compact _ _).isBounded hf hf0
  rw [show dist (MLC.f c a) (MLC.f c 0) = ‖a‖ ^ 2 by
    simp [dist_eq_norm, MLC.f, norm_pow]] at hs
  have he := P.same_residue_of_mem hf (P.inv_phase_sub (Nat.le_add_right _ _) _ hfi)
  rw [P.congr m 1 (i+1) he] at hs
  have hne : ¬ i+1 ≡ j+1 [MOD P.p (m+l)] :=
    fun h => hij (Nat.ModEq.add_right_cancel' _ h)
  rw [dist_eq_norm]
  calc
    _ ≤ P.δ * (P.A ^ l * diam (P.X (m+l) (i+1))) :=
      mul_le_mul_of_nonneg_left (hs.trans (P.inv_phase_step m l (i+1))) P.pos.le
    _ = P.A ^ l * (P.δ * diam (P.X (m+l) (i+1))) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) P.pos.le).trans
        (P.sep _ _ _ hne _ hfi _ hfj)) (pow_nonneg (zero_le_one.trans P.one) _)

/-- Uniform clearance of the negative of any postcritical point, including
points of arbitrary backward addresses and all forward marks. -/
theorem reflected_clearance {a z : ℂ} (ha : a ∈ closure (range (x c)))
    (hz : z ∈ closure (range (x c))) :
    P.reflectionFactor * ‖a‖ ≤ ‖-a - z‖ := by
  rw [← dist_eq_norm]
  by_cases hnear : dist (-a) z < ‖a‖
  · have hpos := dist_nonneg.trans_lt hnear
    obtain ⟨m, hm, hs⟩ := P.post_central_scale ha (norm_pos_iff.mp hpos)
    obtain ⟨i, hi⟩ := P.post_mem_phase ha (m + P.reflectionDepth)
    obtain ⟨j, hj⟩ := P.post_mem_phase hz (m + P.reflectionDepth)
    have htw : dist a (-a) = 2 * ‖a‖ := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul]
      norm_num
    have hfar : ‖a‖ ≤ dist a z := by linarith [dist_triangle_right a (-a) z]
    have hupper : dist a z ≤ 3 * ‖a‖ := by linarith [dist_triangle a (-a) z]
    have hij := P.reflected_phase_split hm hs hi hj hfar
    have hlow := P.reflected_image_lower hm hi hj hij
    have hprod : dist (MLC.f c a) (MLC.f c z) = dist a z * dist (-a) z := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← norm_mul,
        show (a - z) * (-a - z) = -(MLC.f c a - MLC.f c z) by unfold MLC.f; ring, norm_neg]
    rw [hprod] at hlow
    have hA := zero_lt_one.trans_le P.one
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      _ = P.δ * ‖a‖ ^ 2 := by ring
      _ ≤ _ := hlow
      _ ≤ P.A ^ P.reflectionDepth * (3 * ‖a‖ * dist (-a) z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hupper dist_nonneg) (by positivity)
      _ = _ := by ring
  · exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans (le_of_not_gt hnear)

end MandelbrotArea.Kurik.Rate.Phases
