module

public import MandelbrotArea.LocalCubicTargetBlocks
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Selecting a visit with a lower bound for the nearby derivatives
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

/-- Each move at least halves the derivative and buys its own displacement.
This argument does not require that the orbit is recurrent. -/
public lemma select (c : ℂ) (n : ℕ) (u : 0 ≤ A) :
    ∃ i ≤ n, ‖dyn c i‖ ≤ ‖dyn c n‖ ∧
      dist (critical i c) (critical n c)+2*A*‖dyn c i‖ ≤ 2*A*‖dyn c n‖ ∧
      ∀ j ≤ i, dist (critical j c) (critical i c) ≤ A*‖dyn c i‖ →
        ‖dyn c i‖ / 2 ≤ ‖dyn c j‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : ∀ j ≤ n, dist (critical j c) (critical n c) ≤ A*‖dyn c n‖ →
        ‖dyn c n‖ / 2 ≤ ‖dyn c j‖
    · exact ⟨n,le_rfl,le_rfl,by simp,e⟩
    push Not at e
    obtain ⟨j,l,g,t⟩ := e
    have k : j < n := lt_of_le_of_ne l fun a ↦ by
      subst j
      linarith only [t,norm_nonneg (dyn c n)]
    obtain ⟨i,m,v,s,q⟩ := ih j k
    refine ⟨i,m.trans l,by linarith only [v,t,norm_nonneg (dyn c n)],?_,q⟩
    linarith only [s,g,dist_triangle (critical i c) (critical j c) (critical n c),
      mul_le_mul_of_nonneg_left t.le u]

public lemma relative_time (l : n+1 ≤ q*m) (t : i ≤ n) :
    1 ≤ q * share m (i+1) := by
  have a : (i:ℝ)+1 ≤ q*(m:ℝ) := by exact_mod_cast (Nat.succ_le_succ t).trans l
  unfold share
  rw [Nat.cast_succ,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact a

public lemma choose_scale (q : ℕ) (B : ℝ) :
    ∃ N : ℕ, 0 < N ∧ 128*(q:ℝ)^2*(q*(64*B)^2+1) < N := by
  obtain ⟨N,p⟩ := exists_nat_gt (128*(q:ℝ)^2*(q*(64*B)^2+1))
  exact ⟨N,by exact_mod_cast (show 0 < (N:ℝ) from lt_of_le_of_lt (by positivity) p),p⟩

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
