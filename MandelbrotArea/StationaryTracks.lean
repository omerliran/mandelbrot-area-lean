module

public import MandelbrotArea.StationaryAlternate
import MandelbrotArea.StationaryLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform choice of a track

The finite list of tracks fixes a common radius and a common centering
bound before the period and the marked cycle are chosen.
-/

open Set Metric
open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

private lemma chart_clear {x w y : ℂ} {r δ : ℝ} (pr : 0 < r)
    (far : δ ≤ dist y (coord x r w)) : w ∉ chart x r '' ball y δ := by
  rintro ⟨a,ha,rfl⟩
  rw [coord_chart _ _ pr,dist_comm] at far
  exact (mem_ball.mp ha).not_ge far

/-- Uniformly in the period, either the return is injective on an
enlarged disk or the two-period inverse has a competing centered lift. -/
public theorem track_alternative {R η : ℝ} (big : 2 ≤ R) (pos : 0 < η)
    (small : η ≤ 1/65536) :
    ∃ C ρ : ℝ, 8 ≤ C ∧ 0 < ρ ∧ ρ ≤ η/256 ∧
      ∀ {c z : ℂ} {p h : ℕ} {r : ℕ → ℝ} {g : ℂ → ℂ},
      ExactMark c z p → 1 ≤ ‖mulAt c z p‖ → ‖mulAt c z p‖ ≤ 2 →
      (∀ i < p, r i = r 0 * ‖mulAt c z i‖) → Frame c z p r → h < p →
      Inverse c (2*p) (chart (point c z h) (r h)) g (ball 0 (1/16)) →
      g 0 = point c z h →
      InjOn ((quad c)^[p]) (ball (point c z h) (R * r h / 16)) ∨
        ∃ (w : ℂ) (G : ℂ → ℂ), η/4 ≤ ‖w‖ ∧ ‖w‖ ≤ 32*η ∧
          Inverse c (2*p) (chart (point c z h) (r h)) G (ball w ρ) ∧
          G w ≠ g w ∧ Centered c z p h (2*p) r G w C := by
  obtain ⟨δ,dp,U,V,bounds,pick⟩ := tracks pos (by linarith) big
  let d := min δ 1
  have pd : 0 < d := lt_min dp zero_lt_one
  have ds : d ≤ 1 := min_le_right _ _
  have choice (t : ↥U × ↥V) :=
    let u := t.1.val
    let v := t.2.val
    let b := bounds u t.1.property v t.2.property
    let a := pos.le.trans b.1
    let j := b.2.2.2.2
    let l := big.trans b.2.2.1
    let n : ‖stem u v 0‖ = u := by
      rw [stem_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg a,Complex.norm_I,mul_one]
    alternative (continuous_stem u v).continuousOn (continuous_lap u v).continuousOn
      (fun _ hs ↦ stem_inside a j hs) (lap_zero a j).symm
      ((lap_one a j).trans (lap_zero a j).symm) (lap_bijOn u (pos.trans_le (b.1.trans j.le)))
      l pos small (b.1.trans_eq n.symm) (n.trans_le b.2.1) pd ds
  let D := fun t ↦ Classical.choose (choice t)
  obtain ⟨C,bound⟩ := Finite.bddAbove_range D
  refine ⟨max 8 C,η*d/256,le_max_left _ _,by positivity,?_,?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right pos.le ds) (by positivity)
  intro c z p h r g e lo hi s fr hh u base
  let T := (Finset.range (2*p)).image fun i ↦ critical i c
  have card : T.card ≤ 2*p := Finset.card_image_le.trans_eq (Finset.card_range _)
  obtain ⟨k,hk,a,ha,v,hv,far⟩ := pick p (Nat.zero_lt_of_lt hh) (point c z) r T card
    (fun i hi ↦ (fr i hi).1) (fun i hi ↦ (fr i hi).2.1)
  let t : ↥U × ↥V := (⟨a,ha⟩,⟨v,hv⟩)
  obtain ⟨eight,alt⟩ := Classical.choose_spec (choice t)
  have mem (i) (hi : i < 2*p) : critical i c ∈ T :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have pr := (fr k hk).1
  have le : d ≤ δ := min_le_left _ _
  rcases alt e lo hi s fr hh hk u base
      (fun y hy i hi ↦ chart_clear pr (le.trans (far y hy _ (mem i hi)).1))
      (fun y hy i hi ↦ chart_clear pr (le.trans (far y hy _ (mem i hi)).2)) with
      inj | ⟨w,G,low,high,inv,diff,center⟩
  · have lv := (bounds a ha v hv).2.2.1
    exact Or.inl (inj.mono (ball_subset_ball (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right lv (fr h hh).1.le) (by positivity))))
  · have top : D t ≤ C := bound ⟨t,rfl⟩
    exact Or.inr ⟨w,G,low,high,inv,diff,center.mono fr hh
      (lt_of_lt_of_le (by norm_num) eight) (top.trans (le_max_right _ _))⟩

end
end MandelbrotArea.Periods.Stationary
