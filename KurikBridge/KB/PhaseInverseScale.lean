module

public import KB.PhaseInverse

/-!
# Charts in the units of a phase and an observer

The inverse estimate supplies a disk for the forward map in the input
phase as well. Both charts have uniform, nonzero derivative scales.
-/

@[expose] public section
noncomputable section

open Set Metric Function MLC

namespace MandelbrotArea.Kurik.Rate

/-- Affine changes of coordinates on both sides of a holomorphic map. -/
def phaseScale (F : ℂ → ℂ) (a b : ℂ) (D E : ℝ) (w : ℂ) : ℂ :=
  (F (a + D * w) - b) / E

lemma phaseScale_undo {E : ℝ} (hE : 0 < E) (F : ℂ → ℂ) (a b : ℂ) (D : ℝ) (w : ℂ) :
    b + E * phaseScale F a b D E w = F (a + D * w) := by
  have h : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  rw [phaseScale, mul_div_cancel₀ _ h, add_sub_cancel]

private lemma phaseScale_maps {a : ℂ} {D ρ : ℝ} (hD : 0 < D) :
    MapsTo (fun w : ℂ => a + D * w) (ball 0 ρ) (ball a (ρ * D)) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hD.le, mul_comm]
  exact mul_lt_mul_of_pos_right hw hD

lemma phaseScale_chart {F : ℂ → ℂ} {a : ℂ} {D E ρ : ℝ} (hD : 0 < D) (hE : 0 < E)
    (hρ : 0 < ρ) (hd : DifferentiableOn ℂ F (ball a (ρ * D)))
    (hi : InjOn F (ball a (ρ * D))) (b : ℂ) :
    DifferentiableOn ℂ (phaseScale F a b D E) (ball 0 ρ) ∧
    InjOn (phaseScale F a b D E) (ball 0 ρ) ∧
    ‖deriv (phaseScale F a b D E) 0‖ = ‖deriv F a‖ * D / E := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have hm := phaseScale_maps (a := a) (ρ := ρ) hD
  have hA : HasDerivAt (fun w : ℂ => a + D * w) D 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (D : ℂ)).const_add a
  refine ⟨((hd.comp (by fun_prop) hm).sub_const b).div_const _, ?_, ?_⟩
  · intro x hx y hy he
    exact mul_left_cancel₀ hD' (add_left_cancel (hi (hm hx) (hm hy)
      (sub_left_inj.mp ((div_left_inj₀ hE').mp he))))
  · have hf := (hd.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (mul_pos hρ hD)))).hasDerivAt
    have h := ((HasDerivAt.comp_of_eq (x := (0 : ℂ)) hf hA (by simp)).sub_const b).div_const (E : ℂ)
    rw [show deriv (phaseScale F a b D E) 0 = _ from h.deriv, norm_div,
      norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hD.le,
      Real.norm_of_nonneg hE.le]

namespace Phases

variable {c z : ℂ} (P : Phases c) {n i t : ℕ}

/-- A uniform relative input radius on which the forward tail is univalent. -/
def phaseForwardRadius : ℝ := P.inverseRadius / (8 * P.inverseCost)

theorem phaseForwardRadius_pos : 0 < P.phaseForwardRadius :=
  div_pos P.inverseRadius_pos (mul_pos (by norm_num) P.inverseCost_pos)

theorem phase_forward_chart (ht : t < P.p n) (hi : P.p n ∣ i + t)
    (hz : z ∈ P.X n i) :
    InjOn (f c)^[t] (ball z (P.phaseForwardRadius * diam (P.X n i))) ∧
    MapsTo (f c)^[t] (ball z (P.phaseForwardRadius * diam (P.X n i)))
      (ball ((f c)^[t] z) (P.inverseDisk n / 2)) ∧
    diam (P.X n 0) / P.inverseCost ≤ ‖deriv (f c)^[t] z‖ * diam (P.X n i) ∧
    ‖deriv (f c)^[t] z‖ * diam (P.X n i) ≤ P.inverseCost * diam (P.X n 0) := by
  obtain ⟨G, H⟩ := P.exists_phase_branch ht hi hz
  obtain ⟨hlo, hhi⟩ := P.phase_inverse_estimate ht.le hi hz H
  let a := (f c)^[t] z
  let B := ball z (P.phaseForwardRadius * diam (P.X n i))
  let V := ball a (P.inverseDisk n / 2)
  have hs : V ⊆ ball a (P.inverseDisk n) := ball_subset_ball (half_lt_self H.pos).le
  have hcover : B ⊆ G '' V := by
    have h := koebe.quarter (half_pos H.pos) (H.diff.mono hs) (H.inj.mono hs)
    apply Subset.trans _ h
    rw [show G a = z from H.through]
    refine ball_subset_ball ?_
    calc
      _ = P.inverseRadius * (diam (P.X n i) / P.inverseCost) / 8 := by
        unfold phaseForwardRadius
        ring
      _ ≤ P.inverseRadius * (‖deriv G a‖ * diam (P.X n 0)) / 8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo P.inverseRadius_pos.le)
          (by norm_num)
      _ = _ := by unfold inverseDisk; ring
  have hpin : LeftInvOn G (f c)^[t] B := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hcover hu
    rw [H.inv (hs hv)]
  refine ⟨hpin.injOn, ?_, ?_, (P.forward_phase_derivative ht.le hi hz).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) diam_nonneg)⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := hcover hu
    rw [H.inv (hs hv)]
    exact hv
  · rw [div_le_iff₀ P.inverseCost_pos]
    calc
      _ = ‖deriv (f c)^[t] z‖ * (‖deriv G a‖ * diam (P.X n 0)) := by
        rw [← mul_assoc, show ‖deriv (f c)^[t] z‖ * ‖deriv G a‖ = 1 from H.deriv_mul,
          one_mul]
      _ ≤ ‖deriv (f c)^[t] z‖ * (P.inverseCost * diam (P.X n i)) :=
        mul_le_mul_of_nonneg_left hhi (norm_nonneg _)
      _ = _ := by ring

/-- Every regular tail has a uniformly bounded, normalized univalent
forward chart on the same fixed disk. -/
theorem phase_forward_scaled (ht : t < P.p n) (hi : P.p n ∣ i + t)
    (hz : z ∈ P.X n i) :
    let H := phaseScale (f c)^[t] z ((f c)^[t] z) (diam (P.X n i)) (diam (P.X n 0))
    DifferentiableOn ℂ H (ball 0 P.phaseForwardRadius) ∧
      InjOn H (ball 0 P.phaseForwardRadius) ∧ H 0 = 0 ∧
      MapsTo H (ball 0 P.phaseForwardRadius) (ball 0 (P.inverseRadius / 2)) ∧
      1 / P.inverseCost ≤ ‖deriv H 0‖ ∧ ‖deriv H 0‖ ≤ P.inverseCost := by
  obtain ⟨hinj, hmap, hlo, hhi⟩ := P.phase_forward_chart ht hi hz
  obtain ⟨hd, hi', hder⟩ := phaseScale_chart (P.size n i) (P.size n 0)
    P.phaseForwardRadius_pos ((Quad.differentiable_f c).iterate t).differentiableOn hinj
      ((f c)^[t] z)
  refine ⟨hd, hi', by simp [phaseScale], ?_, ?_, ?_⟩
  · intro u hu
    have hh := hmap (phaseScale_maps (a := z) (P.size n i) hu)
    rw [mem_ball_iff_norm] at hh
    rw [mem_ball_zero_iff, phaseScale, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (P.size n 0).le, div_lt_iff₀ (P.size n 0)]
    exact hh.trans_eq (by unfold inverseDisk; ring)
  · rw [hder, le_div_iff₀ (P.size n 0)]
    exact le_trans (by ring_nf; exact le_rfl : _ ≤ diam (P.X n 0) / P.inverseCost) hlo
  · rw [hder, div_le_iff₀ (P.size n 0)]
    exact hhi

/-- The normalized inverse through the address of time minus t. Choosing
the observer scale d equal to its distance from the finite marked set gives
the normalization used for the push argument. -/
theorem phase_observer_inverse (ht : t < P.p n) (hi : P.p n ∣ i + t)
    (a : ℂ) {d : ℝ} (hd : 0 < d) :
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U (ball 0 P.inverseRadius) ∧
      InjOn U (ball 0 P.inverseRadius) ∧
      (∀ w ∈ ball (0 : ℂ) P.inverseRadius,
        (f c)^[t] (a + d * U w) = (diam (P.X n 0) : ℂ) * w) ∧
      a + d * U 0 = P.back t ∧ ‖U 0‖ ≤ (diam (P.X n i) + ‖x c i - a‖) / d ∧
      diam (P.X n i) / P.inverseCost / d ≤ ‖deriv U 0‖ ∧
      ‖deriv U 0‖ ≤ P.inverseCost * diam (P.X n i) / d := by
  obtain ⟨G, hg, hgi, hgf, h0, hlo, hhi⟩ := P.phase_inverse_zero ht hi
  obtain ⟨hU, hUi, hUd⟩ := phaseScale_chart (P.size n 0) hd
    P.inverseRadius_pos hg hgi a
  refine ⟨_, hU, hUi, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hm := phaseScale_maps (a := 0) (P.size n 0) hw
    rw [phaseScale_undo hd, hgf hm]
    exact zero_add _
  · rw [phaseScale_undo hd, mul_zero, add_zero, h0]
  · rw [phaseScale, mul_zero, add_zero, h0, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hd.le]
    refine div_le_div_of_nonneg_right ?_ hd.le
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (dist_triangle _ (x c i) _).trans (add_le_add_left
      (dist_le_diam_of_mem (P.compact n i).isBounded (P.back_mem hi) (P.mem n i)) _)
  · rw [hUd]
    exact div_le_div_of_nonneg_right hlo hd.le
  · rw [hUd]
    exact div_le_div_of_nonneg_right hhi hd.le

end Phases
end MandelbrotArea.Kurik.Rate
