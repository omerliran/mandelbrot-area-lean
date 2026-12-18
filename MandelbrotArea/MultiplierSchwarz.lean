module

public import MandelbrotArea.FastConvergence
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Schwarz inequality for an attracting cycle on the part of a disk in its component

The ambient parameter disk is merely assumed contained in M. A lower
geometric bound on successive differences when the multiplier is nonzero
comes from the selected phase and the exclusion of actual landings.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

variable {p : ℂ}

public lemma slope_limit (h : Phase c p n) :
    Tendsto (fun k ↦ ‖slope n k c‖) atTop (𝓝 ‖mulAt c p (n+1)‖) := by
  have y : Tendsto (fun k ↦ stage n k c) atTop (𝓝 p) := h.selected
  have l : Tendsto (fun k ↦ (c,stage n (k+1) c,stage n k c)) atTop (𝓝 (c,p,p)) :=
    tendsto_const_nhds.prodMk_nhds ((y.comp (tendsto_add_atTop_nat 1)).prodMk_nhds y)
  rw [mulAt,← secant_diag]
  exact ((continuous_secant _).continuousAt.tendsto.comp l).norm

public lemma jump_ne (h : Phase c p n) (d : p ≠ 0) (k : ℕ) :
    jump n k c ≠ 0 := by
  intro e
  have t : IsFixedPt ((quad c)^[n+1]) (stage n k c) := by
    rw [jump,sub_eq_zero,stage_succ] at e
    exact e
  have g : Approaches c (stage n k c) (n+1) (stage n k c) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun i ↦ (t.iterate i).eq.symm)
  exact h.no_hit d k (tendsto_nhds_unique g ((Approaches.back k).mpr h.selected))

public lemma growth {b : ℝ} (u : 0 < b) {m : ℕ} (l : ∀ j ≥ m, b ≤ ‖slope n j c‖) (k : ℕ) :
    b^k * ‖jump n m c‖ ≤ ‖jump n (m+k) c‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc,jump_succ,norm_mul]
    exact mul_le_mul (l _ (Nat.le_add_right _ _)) ih (by positivity) (norm_nonneg _)

public theorem multiplier_le (e : critical n a = 0) (v : ball a r ⊆ M)
    (m : c ∈ ball a r) (h : Phase c p n) :
    ‖mulAt c p (n+1)‖ ≤ dist c a / r := by
  have u := mem_ball.mp m
  have hr := dist_nonneg.trans_lt u
  have l : 0 ≤ dist c a/r := by positivity
  have y : dist c a/r < 1 := (div_lt_one hr).mpr u
  by_contra! t
  obtain ⟨b,g,d⟩ := exists_between t
  have bp := l.trans_lt g
  have w : p ≠ 0 := by
    rintro rfl
    rw [mulAt,(orbit_from_zero _ _).2,norm_zero] at d
    exact bp.not_gt d
  obtain ⟨j,f⟩ := eventually_atTop.1 ((slope_limit h).eventually (le_mem_nhds d))
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (div_pos (norm_pos_iff.mpr (jump_ne h w j)) (by norm_num : (0:ℝ)<4)) ((div_lt_one bp).2 g)
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by norm_num)] at hk
  have a₁ := growth bp f k
  have a₂ := fast e v m (j+k)
  have a₃ := pow_le_pow_of_le_one l y.le (by omega : k ≤ j+k+1)
  linarith

public theorem parameter_bound (b : ↑centers) (v : ball b.val r ⊆ M)
    (t : z ∈ ball (0:ℂ) 1) (m : (inverseBranch b).g z ∈ ball b.val r) :
    ‖z‖ ≤ dist ((inverseBranch b).g z) b.val / r := by
  obtain ⟨l,d⟩ := (inverseBranch b).multiplier t
  obtain ⟨p,w,y,g⟩ := critical_phase l
  have f := multiplier_le (index_spec b).1 v m ⟨NeutralCycle.layer_graph b t,w,y⟩
  rwa [g,mulAt,d] at f

end
end MandelbrotArea.Periods.ReturnRatio
