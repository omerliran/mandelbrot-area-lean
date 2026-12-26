module

public import MandelbrotArea.StationaryMotion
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
# Speeds and derivatives along two paths with a common segment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ} {ρ σ L C : ℝ} {R₀ : ℕ → ℝ}

variable {l d₀ : ℕ}

public lemma Inverse.mono (u : Inverse c m f g V) (op : IsOpen W) (sub : W ⊆ V) :
    Inverse c m f g W :=
  ⟨op,u.inj.mono sub,u.ana.mono sub,fun w h ↦ u.endpt w (sub h)⟩

/-- A longer inverse path determines all earlier positions. -/
public lemma node_drop (c : ℂ) (g : ℂ → ℂ) (w : ℂ) (d : j ≤ l) (v : l ≤ m) :
    point c (node c m g l w) (l-j) = node c m g j w := by
  unfold node point
  rw [← iterate_add_apply,show l-j+(m-l)=m-j by omega]

public lemma Inverse.node_slope (u : Inverse c m f g V)
    (d : j ≤ l) (v : l ≤ m) (hw : w ∈ V) :
    mulAt c (node c m g l w) (l-j) * deriv (node c m g l) w = deriv (node c m g j) w := by
  have t := (state c (node c m g l w) (l-j)).2.comp w
    (u.analytic l w hw).differentiableAt.hasDerivAt
  exact (t.congr_of_eventuallyEq (Eventually.of_forall
    (fun y ↦ (node_drop c g y d v).symm))).deriv.symm

/-- Speeds of partial lifts are derivative ratios. -/
public lemma Inverse.speed_ratio (u : Inverse c m f g V)
    (d : j ≤ l) (v : l ≤ m) (hw : w ∈ V) (r : ℝ) :
    speed c (l-j) r (node c m g l w) * ‖deriv (node c m g j) w‖ =
      r * ‖deriv (node c m g l) w‖ := by
  have s := u.node_slope d v hw
  have a := left_ne_zero_of_mul (s.trans_ne
    ((u.injective (d.trans v)).deriv_ne_zero u.op hw (u.analytic _ _ hw)))
  rw [speed,← s,norm_mul,← mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr a)]

/-- At any point where the paths coincide at some depth, the two
derivatives there agree without tracking the intervening branches. -/
public lemma Inverse.same_node (u : Inverse c m f g V) (v : Inverse c m f G W)
    (hw : w ∈ V) (ht : w ∈ W) (e : node c m g j w = node c m G j w)
    (hj : j ≤ m) (l : ℕ) (hl : l ≤ j) :
    node c m g l w = node c m G l w ∧ deriv (node c m g l) w = deriv (node c m G l) w := by
  have k : node c m g l w = node c m G l w := by
    rw [← node_drop c g w hl hj,e,node_drop c G w hl hj]
  exact ⟨k,by rw [u.node_deriv (hl.trans hj) hw,v.node_deriv (hl.trans hj) ht,k]⟩

/-- Transfer the path estimates on a tail to physical derivative and
displacement estimates in the original chart. -/
public lemma Inverse.tail_bounds (u : Inverse c m f g V) (v : Inverse c m f G W)
    (hw : w ∈ V) (ht : w ∈ W) (e : node c m g j w = node c m G j w)
    (d : j ≤ l) (top : l ≤ m) (pr : 0 < r) (pc : 1 ≤ C)
    (lo : r/8 ≤ ‖deriv (node c m g j) w‖)
    (h : speed c (l-j) r (node c m g l w) / C ≤ speed c (l-j) r (node c m G l w) ∧
      speed c (l-j) r (node c m G l w) ≤ C * speed c (l-j) r (node c m g l w) ∧
      dist (node c m G l w) (node c m g l w) ≤ C * speed c (l-j) r (node c m g l w)) :
    ‖deriv (node c m g l) w‖ / C ≤ ‖deriv (node c m G l) w‖ ∧
      ‖deriv (node c m G l) w‖ ≤ C * ‖deriv (node c m g l) w‖ ∧
      dist (node c m G l w) (node c m g l w) ≤ 8*C * ‖deriv (node c m g l) w‖ := by
  have s := u.speed_ratio d top hw r
  have t := v.speed_ratio d top ht r
  rw [← (u.same_node v hw ht e (d.trans top) _ le_rfl).2] at t
  have p := norm_nonneg (deriv (node c m g j) w)
  refine ⟨(mul_le_mul_iff_right₀ pr).mp ?_,(mul_le_mul_iff_right₀ pr).mp ?_,h.2.2.trans ?_⟩
  · have a := mul_le_mul_of_nonneg_right h.1 p
    rwa [div_mul_eq_mul_div,s,t,mul_div_assoc] at a
  · have a := mul_le_mul_of_nonneg_right h.2.1 p
    rwa [mul_assoc,s,t,mul_left_comm C] at a
  · have b : 0 ≤ speed c (l-j) r (node c m g l w) :=
      div_nonneg pr.le (norm_nonneg _)
    have a := mul_le_mul_of_nonneg_left lo b
    rw [s,← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ)<8),mul_comm _ r,mul_assoc] at a
    have k := (mul_le_mul_iff_right₀ pr).mp a
    exact (mul_le_mul_of_nonneg_left k (one_pos.trans_le pc).le).trans_eq (by ring)

end
end MandelbrotArea.Periods.Stationary
