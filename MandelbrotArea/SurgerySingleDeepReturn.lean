module

public import MandelbrotArea.SurgerySingleDeepCoverage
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
# Returning to the critical value along a precritical sheet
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


public lemma size (s : c ∉ attracting) (p : 0 < r) (G : Pullback c 0 j (32*r) g)
    (e : dist (g 0) c ≤ r^2) : ‖deriv g 0‖ ≤ 640*r^2 := by
  by_contra! t
  have k : ball (0:ℂ) (1/16) ⊆ disk := ball_subset_ball (by norm_num)
  have a := koebe_quarter' (G.ana.mono k) (G.inj.mono k)
  apply s
  rw [attracting]
  apply mem_iUnion.mpr
  refine ⟨j+1,disk_attracts (z:=0) (R:=3*r) (r:=2*r)
    (by positivity) (by linarith only [p]) ?_⟩
  intro x u
  have m : quad c x ∈ ball (g 0) ((1/16)*‖deriv g 0‖/4) := by
    have d : dist (quad c x) c < (3*r)^2 := by
      rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
      exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp u) (norm_nonneg _) (by decide)
    rw [mem_ball]
    linarith only [d,e,t,dist_triangle_right (quad c x) (g 0) c]
  obtain ⟨w,h,b⟩ := a m
  rw [iterate_succ_apply,← b,G.solves w (k h),zero_add,mem_closedBall_zero_iff,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  linarith only [mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp h) p]

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
