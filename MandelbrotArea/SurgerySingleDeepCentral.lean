module

public import MandelbrotArea.SurgeryOneBranchInjection
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Expansion through one unusually small critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


public lemma central (s : c ∉ attracting)
    (u : Backward.Inverse c (critical j c) c j ‖critical j c‖) :
    1 ≤ 64*‖critical j c‖*‖dyn c j‖ := by
  obtain ⟨g,G,o⟩ := u
  have a : 0 < ‖critical j c‖ := G.pos
  have b : 0 < ‖dyn c j‖ := norm_pos_iff.mpr (no_short_of_out s j).nonzero
  have y := G.slope Charts.center_mem
  rw [o] at y
  change ‖dyn c j‖*‖deriv g 0‖ = ‖critical j c‖ at y
  by_contra! v
  have l : 8*‖critical j c‖^2 < ‖deriv g 0‖/4 := by
    apply lt_of_mul_lt_mul_left _ b.le
    linarith only [y,mul_lt_mul_of_pos_right v a,a]
  apply s
  rw [attracting]
  apply mem_iUnion.mpr
  refine ⟨j+1,disk_attracts (z:=c) (R:=8*‖critical j c‖^2)
    (r:=4*‖critical j c‖^2) (by positivity) (by linarith only [sq_pos_of_pos a]) ?_⟩
  intro x m
  obtain ⟨z,t,rfl⟩ := koebe_quarter G.ana G.inj (ball_subset_ball l.le (show x ∈ ball (g 0) (8*‖critical j c‖^2) by rwa [o]))
  rw [iterate_succ_apply',G.solves z t,quad,mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have e : ‖(‖critical j c‖:ℂ)*z‖ < ‖critical j c‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a.le]
    exact mul_lt_of_lt_one_right a (mem_ball_zero_iff.mp t)
  rw [show 4*‖critical j c‖^2 = (2*‖critical j c‖)^2 by ring]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le _ _).trans (by linarith only [e])) _

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
