module

public import MandelbrotArea.StationarySlope
public import MandelbrotArea.StationaryPrincipal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pullback identities for the normalized profile

The chart derivative cancels the derivative of its inverse coordinate.
The profile and its weighted pullback thus have the same scalar factor
at each nonzero argument. This gives both the norm of the difference
and the triangle defect in the original coordinates.
-/

open Set Function Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {X w : ℂ} {H T g Q : ℂ → ℂ} {M r : ℝ}

private lemma coord_pull (p : 0 < r) (a : AnalyticAt ℂ g w)
    (eq : T = coord X r ∘ g) (Q : ℂ → ℂ) :
    deriv T w ^ 2 * pull Q (chart X r) (T w) = pull Q g w := by
  have atw : chart X r (T w) = g w := by rw [eq,comp_apply,chart_coord _ _ p]
  have slope : deriv T w * (r:ℂ) = deriv g w := by
    rw [eq,((coord_deriv X r _).comp w a.differentiableAt.hasDerivAt).deriv,
      div_mul_eq_mul_div,one_mul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
  rw [pull,pull,(chart_deriv _ _ _).deriv,atw,← mul_assoc,← mul_pow,slope]

/-- At nonzero arguments both real comparisons use exactly the same
normalization as the original complex pullback. -/
public theorem weights (p : 0 < r) (m : 0 < M) (a : AnalyticOnNhd ℂ g (ball 0 (1/16)))
    (eq : T = coord X r ∘ g)
    (val : ∀ w ∈ ball (0:ℂ) (1/4), w ≠ 0 → H w = w^2 * pull Q (chart X r) w / (M:ℂ))
    (fix : T 0 = 0) (hw : w ∈ ball (0:ℂ) (1/256)) (ne : w ≠ 0)
    (ht : T w ∈ ball (0:ℂ) (1/4)) (nt : T w ≠ 0) :
    weighted H T w = w^2 * pull Q g w / (M:ℂ) ∧
      ‖H w - weighted H T w‖ / ‖w‖^2 = ‖pull Q (chart X r) w - pull Q g w‖ / M ∧
      (‖weighted H T w‖ + ‖H w - weighted H T w‖ - ‖H w‖) / ‖w‖^2 =
        (‖pull Q g w‖ + ‖pull Q (chart X r) w - pull Q g w‖ - ‖pull Q (chart X r) w‖) / M := by
  have an := a w (ball_subset_ball (by norm_num : (1:ℝ)/256 ≤ 1/16) hw)
  have hy := val w (ball_subset_ball (by norm_num : (1:ℝ)/256 ≤ 1/4) hw) ne
  have wt : weighted H T w = w^2 * pull Q g w / (M:ℂ) := by
    rw [weighted_eq H fix ne,val _ ht nt,div_pow,mul_pow,← mul_div_assoc,← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 nt),mul_assoc,coord_pull p an eq Q]
  have scale (A : ℂ) : ‖w^2 * A / (M:ℂ)‖ / ‖w‖^2 = ‖A‖ / M := by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg m.le,
      div_right_comm,mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))]
  have diff : ‖H w - weighted H T w‖ / ‖w‖^2 =
      ‖pull Q (chart X r) w - pull Q g w‖ / M := by
    rw [hy,wt,← sub_div,← mul_sub,scale]
  refine ⟨wt,diff,?_⟩
  rw [sub_div,add_div,diff,wt,hy,scale,scale,sub_div,add_div]

/-- In its own input coordinates the principal inverse fixes zero, with
slope modulus equal to the reciprocal squared multiplier modulus. -/
public theorem principal_weight {c z : ℂ} {p h : ℕ} {r : ℕ → ℝ}
    (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (hi : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (hh : h < p)
    (u : Inverse c (2*p) (chart (point c z h) (r h)) g (ball 0 (1/16)))
    (base : g 0 = point c z h) :
    let T := coord (point c z h) (r h) ∘ g
    AnalyticOnNhd ℂ T (ball 0 (1/16)) ∧ InjOn T (ball 0 (1/16)) ∧ T 0 = 0 ∧
      1/4 ≤ ‖deriv T 0‖ ∧ ‖deriv T 0‖ ≤ 1 ∧ ‖deriv T 0‖ = 1 / ‖mulAt c z p‖^2 := by
  intro T
  have mem : (0:ℂ) ∈ ball 0 (1/16) := mem_ball_self (by norm_num)
  have rp := (fr h hh).1
  obtain ⟨_,lower,upper⟩ := principal_bounds e lo hi s fr hh u mem base (2*p) le_rfl
  have lab : label p h (2*p) = h := by rw [label,Nat.add_sub_cancel,Nat.mod_eq_of_lt hh]
  have inj := u.injective (j := 2*p) le_rfl
  rw [node_last] at inj
  rw [node_last,lab] at lower upper
  refine ⟨fun w hw ↦ (coord_analytic _ _ _).comp (u.ana w hw),
    (coord_injective _ rp).comp_injOn inj,?_,?_⟩
  · unfold T
    rw [comp_apply,base,coord_self]
  have d : ‖deriv T 0‖ = ‖deriv g 0‖ / r h := by
    unfold T
    rw [((coord_deriv _ _ _).comp 0 (u.ana _ mem).differentiableAt.hasDerivAt).deriv,
      norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg rp.le,
      div_mul_eq_mul_div,one_mul]
  rw [d,le_div_iff₀ rp,div_le_one rp]
  refine ⟨by linarith only [lower],upper,?_⟩
  rw [principal_deriv e hh u mem base,norm_div,Complex.norm_real,
    Real.norm_of_nonneg rp.le,norm_pow,div_right_comm,div_self rp.ne']

end
end MandelbrotArea.Periods.Stationary
