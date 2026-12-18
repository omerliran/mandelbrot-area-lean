module

public import MandelbrotArea.DiskPullbacks
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform expansion of preimages of an escaping point

The annulus between radii four and six can be visited only once.
Bounded multipliers at arbitrarily deep preimages of five would
produce infinitely many disjoint disks of a fixed positive radius
in a bounded region.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Expansion
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}

@[expose] public def Large (c y : ℂ) :=
  ∀ B : ℝ, 0 < B → ∀ᶠ n : ℕ in atTop, ∀ x, (quad c)^[n] x = y → B < ‖mulAt c x n‖

public lemma leaves (h : c ∈ M) (v : 4 ≤ ‖x‖) (a : 0 < i) :
    6 < ‖(quad c)^[i] x‖ := by
  have step (z : ℂ) (l : 4 ≤ ‖z‖) : 6 < ‖quad c z‖ := by
    have t := norm_sub_norm_le (z^2) (-c)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at t
    unfold quad
    nlinarith [show ‖c‖ ≤ 2 from critical_bound h 0]
  induction i,a using Nat.le_induction with
  | base => exact step _ v
  | succ i _ ih => rw [iterate_succ_apply']; exact step _ (by linarith)

public lemma shell (h : c ∈ M) (a : 0 < B) (m : (quad c)^[n] x = 5)
    (b : ‖mulAt c x n‖ ≤ B) (l : dist z x < B⁻¹/4) :
    4 < ‖(quad c)^[n] z‖ ∧ ‖(quad c)^[n] z‖ < 6 := by
  have o : misses c 5 1 := by
    intro i t
    rw [mem_ball,dist_eq_norm,norm_sub_rev] at t
    have u := norm_sub_norm_le (5:ℂ) (critical i c)
    rw [show ‖(5:ℂ)‖ = 5 by norm_num] at u
    linarith [critical_bound h i]
  obtain ⟨g,k,rfl⟩ := pullback one_pos o m
  have d : B⁻¹ ≤ ‖deriv g 0‖ := by
    rw [inv_le_iff_one_le_mul₀ a,mul_comm]
    exact (k.slope Charts.center_mem).symm.trans_le (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  have u : z ∈ ball (g 0) (1*‖deriv g 0‖/4) := mem_ball.mpr (by linarith)
  obtain ⟨w,hw,rfl⟩ := koebe_quarter' k.ana k.inj u
  rw [k.solves w hw,Complex.ofReal_one,one_mul]
  have p := norm_sub_norm_le (5:ℂ) (-w)
  have t := norm_add_le (5:ℂ) w
  rw [sub_neg_eq_add,norm_neg] at p
  rw [show ‖(5:ℂ)‖ = 5 by norm_num] at t p
  constructor <;> linarith [mem_ball_zero_iff.mp hw]

public theorem five (h : c ∈ M) : Large c 5 := by
  intro B a
  by_contra! t
  obtain ⟨N,v,l⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp t)
  choose w m e using l
  have b (i : ℕ) : w i ∈ closedBall (0:ℂ) 6 := by
    rw [mem_closedBall_zero_iff]
    have p := (shell h a (m i) (e i) (show dist (w i) (w i) < B⁻¹/4 by
      rw [dist_self]; positivity)).2
    rcases (N i).eq_zero_or_pos with s | s
    · rw [s,iterate_zero_apply] at p; exact p.le
    · by_contra! q
      exact (leaves h (by linarith : 4 ≤ ‖w i‖) s).not_ge p.le
  obtain ⟨z,_,φ,k,u⟩ := (isCompact_closedBall (0:ℂ) 6).tendsto_subseq b
  obtain ⟨i,d⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp u (B⁻¹/4) (by positivity))
  have s (j) (p : i ≤ j) := shell h a (m (φ j)) (e (φ j)) (by
    rw [dist_comm]; exact d j p)
  have r := (s (i+1) (Nat.le_succ i)).2
  have q := v (k (Nat.lt_succ_self i))
  have g := leaves h (s i le_rfl).1.le (Nat.sub_pos_of_lt q)
  rw [← iterate_add_apply,Nat.sub_add_cancel q.le] at g
  exact g.not_ge r.le

end
end MandelbrotArea.Periods.Renorm.Expansion
