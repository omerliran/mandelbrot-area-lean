module

public import MandelbrotArea.LocalBackward
public import MandelbrotArea.Stability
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform contraction on moving disks

The secant of the forward iterate gives one constant for all
parameters and all target points close enough to the continued cycle.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

variable {G H : ℂ × ℂ → ℂ} {b : ℂ → ℂ} {A : ℝ}

public structure Disk (b : ℂ → ℂ) (G : ℂ × ℂ → ℂ) (q : ℕ) (A d k : ℝ) (s : ℂ) : Prop where
  back : ∀ z, dist z (b s) ≤ A → Back G q d s z
  contracts : ∀ z, dist z (b s) ≤ A → dist (G (s,z)) (b s) ≤ k * dist z (b s)

public theorem Base.disk (h : Base c q) (a : Cycle c q b) :
    ∃ G A d k, 0 < A ∧ 0 < d ∧ 0 < k ∧ k < 1 ∧
      ∀ᶠ s in 𝓝 c, Disk b G q A d k s := by
  have e := h.repels
  obtain ⟨K,y,w⟩ := exists_between e
  have u := lt_trans zero_lt_one y
  obtain ⟨L,δ,p,j,t⟩ := inverse h.fixed (norm_pos_iff.mp (u.trans w))
  have l : ContinuousAt L (c,-c) := t.self_of_nhds.analytic.continuousAt
  have m : ContinuousAt (fun v : ℂ × ℂ ↦ ‖secant v.1 (L v) (b v.1) q‖) (c,-c) :=
    ((continuous_secant q).continuousAt.comp
      (continuousAt_fst.prodMk_nhds (l.prodMk_nhds (a.analytic.continuousAt.comp
        continuousAt_fst)))).norm
  have s : K < ‖secant c (L (c,-c)) (b c) q‖ := by
    rw [j,a.start,secant_diag]; exact w
  obtain ⟨R,g,v⟩ := Metric.eventually_nhds_iff.mp (t.and (m.tendsto.eventually_const_lt s))
  have f : Tendsto b (𝓝 c) (𝓝 (-c)) := a.start ▸ a.analytic.continuousAt.tendsto
  refine ⟨L,R/3,δ,K⁻¹,by positivity,p,inv_pos.mpr u,inv_lt_one_of_one_lt₀ y,?_⟩
  filter_upwards [a.fixes,ball_mem_nhds c g,f (ball_mem_nhds _ (show 0 < R/3 by positivity))]
    with x hx sx bx
  have o (z : ℂ) (hz : dist z (b x) ≤ R/3) :
      Back L q δ x z ∧ K < ‖secant x (L (x,z)) (b x) q‖ := by
    refine v (y := (x,z)) ?_
    rw [Prod.dist_eq]
    exact max_lt sx ((dist_triangle z (b x) _).trans_lt (by
      change dist (b x) (-c) < R/3 at bx
      change dist z (b x) + dist (b x) (-c) < R
      linarith))
  refine ⟨fun z hz ↦ (o z hz).1,fun z hz ↦ ?_⟩
  have D := distance_eq x (L (x,z)) (b x) q
  change dist (point _ _ _) (point _ _ _) = _ at D
  rw [(o z hz).1.value,hx] at D
  rw [le_inv_mul_iff₀ u,D]
  exact mul_le_mul_of_nonneg_right (o z hz).2.le dist_nonneg

end
end MandelbrotArea.Periods.Renorm.Landing
