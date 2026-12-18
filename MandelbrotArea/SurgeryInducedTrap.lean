module

public import MandelbrotArea.SurgeryInducedSlope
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
# An omitted orbit point controls the normalized inverse derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}

variable {P : Coordinates T}

namespace Pull
variable (branch : Pull P c x y n R g)
include branch

public theorem limit (d : c ∉ test n) (u : 0 < b) (v : b < 1) :
    b*‖deriv g 0‖ ≤ (1+b)^2*(P.sep x y+b*R) := by
  by_contra! e
  have k : b*R < 1 := (mul_le_of_le_one_right u.le branch.small).trans_lt v
  have t : b*R < b/(1+b)^2*‖deriv g 0‖ - P.sep x y := by
    rw [lt_sub_iff_add_lt,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith only [e]
  obtain ⟨A,l,m⟩ := exists_between (lt_min k t)
  obtain ⟨a,o⟩ := lt_min_iff.mp m
  apply d
  apply chart_trap (P.bij y branch.target) (mul_pos u branch.positive) l a
  rintro _ ⟨w,j,rfl⟩
  have q := (ball_subset_ball a.le j : w ∈ Renorm.disk)
  have f := P.gap branch.source branch.target q
  have h : P.loc x (P.chart y w) ∈
      ball (g 0) (b/(1+b)^2*‖deriv g 0‖) := by
    rw [branch.center,mem_ball_zero_iff]
    exact f.trans_lt (by linarith only [o,mem_ball_zero_iff.mp j])
  obtain ⟨z,r,wz⟩ := Univalent.round_image branch.analytic branch.inj u.le v h
  refine ⟨(R:ℂ)*z,mem_closedBall_zero_iff.mpr ?_,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg branch.positive.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp r) branch.positive.le
  rw [← branch.solves _ (closedBall_subset_ball v r),wz,
    P.apply_loc branch.source ((P.bij y branch.target).bij.mapsTo q)]
end Pull
end Induced

end
end MandelbrotArea.Periods.Surgery
