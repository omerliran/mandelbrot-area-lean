module

public import MandelbrotArea.SurgeryCircuitQuotient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# A uniform polynomial bound after removing the multiplier power
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

/-- Divide off the exact multiplier power on a smaller disk. -/
public theorem multiplier (V : ↑components) (n : ℕ) (p : 0 < r) (l : r < 1)
    (v : ‖z‖ ≤ r) :
    (1-r)^2 * r^(n/period V) * ‖dyn (Arc.extended V z) n‖ ≤
      16*‖z‖^(n/period V) * ‖dyn (Arc.extended V z) (n%period V)‖ := by
  obtain ⟨G,a,t⟩ := divide V n
  let k := n/period V
  have y := sub_pos.mpr l
  have d : 0 < (1-r)^2*r^k := by positivity
  have j : closedBall (0:ℂ) r ⊆ closedBall 0 1 := closedBall_subset_closedBall l.le
  have b : ‖G z‖ ≤ 16 / ((1-r)^2*r^k) := by
    rw [← closure_ball _ p.ne'] at j
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (a.mono j).differentiableOn.diffContOnCl
    · intro w m
      rw [frontier_ball _ p.ne',mem_sphere_zero_iff_norm] at m
      have u : w ∈ Renorm.disk := mem_ball_zero_iff.mpr (m.trans_lt l)
      obtain ⟨q,j⟩ := t w (ball_subset_closedBall u)
      have g := arc V u n
      rw [m,j,norm_mul,norm_mul,norm_pow,m] at g
      rw [le_div_iff₀ d]
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr q)
      linarith only [g]
    rw [closure_ball _ p.ne']
    exact mem_closedBall_zero_iff.mpr v
  rw [(t z (j (mem_closedBall_zero_iff.mpr v))).2,norm_mul,norm_mul,norm_pow]
  have m := mul_le_mul_of_nonneg_right ((le_div_iff₀ d).mp b)
    (mul_nonneg (pow_nonneg (norm_nonneg z) k)
      (norm_nonneg (dyn (Arc.extended V z) (n%period V))))
  unfold k at *
  linarith only [m]

end Circuit

end
end MandelbrotArea.Periods.Surgery
