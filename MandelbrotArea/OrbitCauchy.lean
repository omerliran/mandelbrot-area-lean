module

public import MandelbrotArea.PoleCharge
public import MandelbrotArea.Expansion
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The Cauchy transform of an atomic measure on a bounded orbit

Absolute convergence is local on the escaping set. Summing the
cost for a simple pole gives a finite positive charge there.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

@[expose] public def Inside (c : ℂ) (x : ℕ → ℂ) :=
  ∀ i k : ℕ, ‖(quad c)^[k] (x i)‖ ≤ 2

@[expose] public def transform (x b : ℕ → ℂ) (z : ℂ) := ∑' i, b i / (z-x i)

@[expose] public def weighted (x b : ℕ → ℂ) (X : Set ℂ) :=
  64 * ∑' i, ‖b i‖ * cost (x i) X

public lemma crit_inside (a : c ∈ M) : Inside c (fun i ↦ critical i c) := by
  intro i k
  dsimp only
  rw [critical_eq,← iterate_add_apply,← critical_eq]
  exact critical_bound a _

public lemma Inside.norm (a : Inside c x) (i : ℕ) : ‖x i‖ ≤ 2 := a i 0

public lemma Inside.far (a : Inside c x) (e : Esc c z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ ‖z-x i‖ := by
  obtain ⟨k,h⟩ := e
  have t : Continuous ((quad c)^[k]) :=
    (continuous_iff_continuousAt.mpr (fun w ↦ (quad_deriv c w).continuousAt)).iterate k
  have l := t.continuousAt.norm.eventually
    (lt_mem_nhds (show 2 < ‖(quad c)^[k] z‖ by linarith))
  obtain ⟨δ,p,u⟩ := Metric.eventually_nhds_iff.mp l
  refine ⟨δ,p,fun i ↦ le_of_not_gt fun w ↦ ?_⟩
  have j : dist (x i) z < δ := by rw [dist_comm,dist_eq_norm]; exact w
  exact (a i k).not_gt (u j)

public lemma Inside.ne (a : Inside c x) (e : Esc c z) (i : ℕ) : z-x i ≠ 0 := by
  obtain ⟨_,p,t⟩ := a.far e
  exact norm_pos_iff.mp (p.trans_le (t i))

public lemma terms (a : Inside c x) (u : Summable (fun i ↦ ‖b i‖)) (e : Esc c z) :
    Summable (fun i ↦ b i / (z-x i)) := by
  obtain ⟨δ,p,t⟩ := a.far e
  refine .of_norm_bounded (u.div_const δ) fun i ↦ ?_
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) p (t i)

public lemma weights (x : ℕ → ℂ) (u : Summable (fun i ↦ ‖b i‖)) (X : Set ℂ) :
    Summable (fun i ↦ ‖b i‖ * cost (x i) X) :=
  .of_nonneg_of_le (fun i ↦ mul_nonneg (norm_nonneg (b i)) ((cost_charge (x i)).nonneg X))
    (fun i ↦ mul_le_mul_of_nonneg_left (cost_bound (x i) X) (norm_nonneg _))
      (u.mul_right (32*π))

public lemma weighted_charge (x : ℕ → ℂ) (u : Summable (fun i ↦ ‖b i‖)) :
    Charge (weighted x b) :=
  (series (fun i ↦ (cost_charge (x i)).scale (norm_nonneg (b i))) (weights x u)).scale
    (by norm_num)

end
end MandelbrotArea.Periods.SummableOrbit
