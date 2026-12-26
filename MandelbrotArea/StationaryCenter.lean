module

public import MandelbrotArea.StationaryNode
public import MandelbrotArea.StationaryCrowding
public import MandelbrotArea.PhysicalGrowth
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Control in frame coordinates after a partial change of inverse
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ} {ρ σ L C : ℝ} {r₀ : ℕ → ℝ} {h l : ℕ} {η : ℝ}

/-- The principal path is centered near its marked orbit and its
derivatives are comparable to the frame at every depth. -/
public theorem principal_centered (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (hi : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r₀ i = r₀ 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r₀) (hh : h < p)
    (u : Inverse c (2*p) (chart (point c z h) (r₀ h)) g (ball 0 (1/16)))
    (base : g 0 = point c z h) (hw : ‖w‖ ≤ 1/1024) :
    Centered c z p h (2*p) r₀ g w 8 := by
  intro j hj
  let i := label p h j
  let F := node c (2*p) g j
  have ap : 0 < r₀ i := (fr _ (label_lt (Nat.zero_lt_of_lt hh) _ _)).1
  obtain ⟨mark,dl,du⟩ := principal_bounds e lo hi s fr hh u
    (mem_ball_self (by norm_num)) base j hj
  have a := u.analytic j
  have inj := u.injective hj
  obtain ⟨d,b⟩ := Renorm.Visits.physical_growth a inj
    (show 8*dist w 0 < 1/16 by rw [dist_zero_right]; linarith)
  have sub : ball w (1/32) ⊆ ball (0:ℂ) (1/16) :=
    ball_subset_ball' (by rw [dist_zero_right];linarith)
  have v := (Renorm.Visits.physical_growth (a.mono sub) (inj.mono sub)
    (show 8*dist 0 w < 1/32 by rw [dist_zero_left];linarith)).2
  change dist (F w) (point c z i) ≤ 8*r₀ i ∧ r₀ i / 8 ≤ ‖deriv F w‖ ∧ ‖deriv F w‖ ≤ 8*r₀ i
  rw [mark,dist_zero_right] at d
  have b' := d.trans (mul_le_mul_of_nonneg_left du (by positivity))
  exact ⟨b'.trans (mul_le_mul_of_nonneg_right (by linarith) ap.le),by
    unfold F i; linarith only [dl,v],by unfold F i at *; linarith only [du,b,ap]⟩

public lemma Centered.mono (a : Centered c z p h m r₀ g w C)
    (fr : Frame c z p r₀) (hh : h < p) (pC : 0 < C) (s : C ≤ L) :
    Centered c z p h m r₀ g w L := by
  intro j hj
  obtain ⟨u,v,t⟩ := a j hj
  have r := (fr _ (label_lt (Nat.zero_lt_of_lt hh) h j)).1
  have k := mul_le_mul_of_nonneg_right s r.le
  exact ⟨u.trans k,(div_le_div_of_nonneg_left r.le pC s).trans v,t.trans k⟩

/-- A uniform comparison of the speeds of all nodes past a split
controls the entire second path, including the common prefix. -/
public lemma Centered.transport (a : Centered c z p h m r₀ g w 8)
    (fr : Frame c z p r₀) (hh : h < p)
    (u : Inverse c m f g V) (v : Inverse c m f G W) (hw : w ∈ V) (ht : w ∈ W)
    (hj : j ≤ m) (e : node c m g j w = node c m G j w) (pc : 1 ≤ C)
    (step : ∀ d ≤ m-j,
      let x := point c (g w) (m-j-d)
      let y := point c (G w) (m-j-d)
      let r := r₀ (label p h j)
      speed c d r x/C ≤ speed c d r y ∧ speed c d r y ≤ C*speed c d r x ∧
        dist y x ≤ C*speed c d r x) :
    Centered c z p h m r₀ G w (72*C) := by
  intro l hl
  have r := (fr _ (label_lt (Nat.zero_lt_of_lt hh) h l)).1
  have rj := (fr _ (label_lt (Nat.zero_lt_of_lt hh) h j)).1
  have pC := one_pos.trans_le pc
  rcases le_total l j with d|d
  · obtain ⟨b,w'⟩ := u.same_node v hw ht e hj l d
    rw [← b,← w']
    exact a.mono fr hh (by norm_num) (by linarith : (8:ℝ) ≤ 72*C) l hl
  have t := step (l-j) (by omega)
  rw [show m-j-(l-j) = m-l by omega] at t
  obtain ⟨lo,hi,b⟩ := u.tail_bounds v hw ht e d hl rj pc (a j hj).2.1 t
  obtain ⟨q,floor,ceil⟩ := a l hl
  refine ⟨(dist_triangle _ _ _).trans (add_le_add b q) |>.trans ?_,?_,hi.trans ?_⟩
  · have s := mul_le_mul_of_nonneg_left ceil (show 0 ≤ 8*C by positivity)
    nlinarith only [s,mul_le_mul_of_nonneg_right pc r.le]
  · apply le_trans _ lo
    rw [div_le_div_iff₀ (by positivity) pC]
    nlinarith only [mul_le_mul_of_nonneg_right floor pC.le,mul_pos pC r]
  · nlinarith only [mul_le_mul_of_nonneg_left ceil pC.le,mul_pos pC r]

end
end MandelbrotArea.Periods.Stationary
