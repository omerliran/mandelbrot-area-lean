module

public import MandelbrotArea.RescaleOrbitFree
public import MandelbrotArea.RescaleBlocker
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Detecting an obstruction for a nearby starting point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

/-- The endpoint can come from any starting point. -/
public lemma moving_block (p : 0 < r) (e : l ≤ n)
    (a : 4*dist ((quad c)^[n-l] x) c*‖deriv ((quad c)^[l]) ((quad c)^[n-l] x)‖ < r) :
    ∃ m ≤ l, ∃ g, Pullback c ((quad c)^[n] x) m r g ∧ g 0 = (quad c)^[n-m] x ∧
      c ∈ g '' disk := by
  by_contra! v
  have h : ∀ m ≤ l, Backward.Inverse c ((quad c)^[n] x) ((quad c)^[n-m] x) m r := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact land p rfl (fun _ t ↦ by omega)
    | succ m ih =>
      intro t
      obtain ⟨g,u,b⟩ := ih (by omega)
      apply Backward.advance u _ (v m (by omega) g u b)
      rw [b,show n-m=n-(m+1)+1 by omega,iterate_succ_apply']
  obtain ⟨g,u,b⟩ := h l le_rfl
  have k : ‖deriv g 0‖ ≤ 4*dist ((quad c)^[n-l] x) c := by
    by_contra! y
    apply v l le_rfl g u b
    apply koebe_quarter u.ana u.inj
    rw [mem_ball,b,dist_comm]
    linarith only [y]
  have d := u.slope Charts.center_mem
  rw [b] at d
  rw [(state c _ l).2.deriv] at a
  change 4*dist ((quad c)^[n-l] x) c*‖mulAt c ((quad c)^[n-l] x) l‖ < r at a
  linarith only [d,a,mul_le_mul_of_nonneg_right k (norm_nonneg (mulAt c ((quad c)^[n-l] x) l))]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
