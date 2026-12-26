module

public import MandelbrotArea.StationaryFloor
public import MandelbrotArea.StationaryProfile
public import MandelbrotArea.StationaryCenter
public import MandelbrotArea.StationaryIdentity
import MandelbrotArea.StationaryMassImage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Ray.Koebe.Koebe

/-!
# Mass on a centered alternate branch

At the end of two periods the inverse returns to the original label.
In that chart the image contains a disk of uniform radius by Koebe's
quarter theorem.
-/

open Set Filter Function Metric MeasureTheory

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {C ρ : ℝ}

private lemma alternate_cover {X w : ℂ} {r : ℝ} {G : ℂ → ℂ}
    (pr : 0 < r) (hp : 0 < ρ) (a : AnalyticOnNhd ℂ G (ball w ρ))
    (inj : InjOn G (ball w ρ)) (lower : r / C ≤ ‖deriv G w‖) :
    let T := coord X r ∘ G
    ball (T w) (ρ/16 * (1/C) / 4) ⊆ T '' closedBall w (ρ/16) := by
  intro T
  have sub : ball w (ρ/16) ⊆ ball w ρ := ball_subset_ball (by linarith only [hp])
  have an : AnalyticOnNhd ℂ T (ball w ρ) :=
    fun x hx ↦ (coord_analytic _ _ _).comp (a x hx)
  have i : InjOn T (ball w ρ) := (coord_injective _ pr).comp_injOn inj
  have d : 1/C ≤ ‖deriv T w‖ := by
    unfold T
    rw [((coord_deriv _ _ _).comp w (a w (mem_ball_self hp)).differentiableAt.hasDerivAt).deriv,
      norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg pr.le,
      div_mul_eq_mul_div, one_mul, le_div_iff₀ pr, div_mul_eq_mul_div, one_mul]
    exact lower
  refine (ball_subset_ball ?_).trans
    ((koebe_quarter' (an.mono sub) (i.mono sub)).trans (image_mono ball_subset_closedBall))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d (by positivity)) (by positivity)

/-- Every centered inverse branch carries a fixed positive fraction of
the profile scale on the inner closed disk. -/
public theorem alternate_mass (hc : 8 ≤ C) (hp : 0 < ρ) (hs : ρ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c z : ℂ} {p h : ℕ} {r : ℕ → ℝ} {Q H G : ℂ → ℂ}
      {M : ℝ} {w : ℂ}, Frame c z p r → h < p → Invariant c z p Q →
      Profile (pull Q (chart (point c z h) (r h))) H M →
      Inverse c (2*p) (chart (point c z h) (r h)) G (ball w ρ) →
      Centered c z p h (2*p) r G w C →
      (∀ x ∈ closedBall w (ρ/16), ∀ i < p, chart (point c z h) (r h) x ≠ point c z i) →
      ε*M ≤ mass Q G (closedBall w (ρ/16)) := by
  have one : 1 ≤ C := by linarith only [hc]
  have cp := zero_lt_one.trans_le one
  have small : ρ/16 * (1/C) / 4 ≤ 1 := by
    have b := mul_le_of_le_one_right (by positivity : 0 ≤ ρ/16) ((div_le_one cp).mpr one)
    linarith only [b, hs]
  obtain ⟨ε, pos, low⟩ := floor_mass one (by positivity) small
  refine ⟨ε, pos, ?_⟩
  intro c z p h r Q H G M w fr hh inv prof u center away
  have rp := (fr h hh).1
  have lab : label p h (2*p) = h := by rw [label, Nat.add_sub_cancel, Nat.mod_eq_of_lt hh]
  obtain ⟨near, slope, _⟩ := center (2*p) le_rfl
  rw [node_last, lab] at near slope
  have inj := u.injective (j := 2*p) le_rfl
  rw [node_last] at inj
  let T := coord (point c z h) (r h) ∘ G
  have site : ‖T w‖ ≤ C := by
    unfold T
    rw [comp_apply, coord_norm _ _ rp, div_le_iff₀ rp]
    exact near
  have cover := alternate_cover (X := point c z h) rp hp u.ana inj slope
  have sub : closedBall w (ρ/16) ⊆ ball w ρ := closedBall_subset_ball (by linarith only [hp])
  have k := isCompact_closedBall w (ρ/16)
  have it := (u.integrable inv k sub away).2
  obtain ⟨im, eq⟩ := image_mass (X := point c z h) rp u.op u.ana inj k sub it
  obtain ⟨I, e, b, j, mem, zero, sep, coef, form, edge, hit⟩ := prof.data
  rw [← eq]
  refine (low mem zero sep prof.one coef form edge hit (T w) site (im.mono_set cover)).trans ?_
  exact setIntegral_mono_set im.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ @cover _)

end
end MandelbrotArea.Periods.Stationary
