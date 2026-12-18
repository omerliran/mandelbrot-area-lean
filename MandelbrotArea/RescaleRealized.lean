module

public import MandelbrotArea.RescaleExpansion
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
# The critical value itself realizes each large jump
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

variable {H : ℝ}

/-- The earlier and later terms and both derivatives are evaluated
on the orbit starting at the critical value. -/
public structure Active (c : ℂ) (n : ℕ) (K : ℝ) (i j : ℕ) : Prop extends Jump c c n K i j where
  grow : K*‖critical i c‖^2 < ‖critical j c‖^2
  expand : K*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖
  small : K*‖critical (gap i j) c‖ ≤ ‖critical j c‖

@[expose] public def threshold (H K : ℝ) :=
  max (price H (allowance*(1024*K))) (price H K)

public lemma realized (s : c ∈ exceptional) (k : 144 ≤ K) (b : threshold H K < B)
    (t : Transported c w n H) (a : Jump c w n B i j) :
    Active c n K i j := by
  have v : 1 ≤ K := by linarith only [k]
  have y : 0 < K := one_pos.trans_le v
  have w' : NoShort c n := fun _ _ g ↦ s.2 (mem_iUnion.mpr ⟨_,g⟩)
  obtain ⟨b',u⟩ := max_lt_iff.mp b
  have h := t.branch s.2 (by linarith only [k]) b' a
  have g : i+1+gap i j = j := by have := a.lt; unfold gap; omega
  have m := h.across rfl g
  have d : K*‖critical i c‖^2 < ‖critical j c‖^2 := by
    have r := pow_le_pow_left₀ (mul_nonneg h.positive.le (norm_nonneg _)) m 2
    rw [critical_eq i]
    change K*sqsize c c i < _
    linarith only [r,mul_lt_mul_of_pos_right (h.gain w') h.positive]
  have e : K * ‖critical (gap i j) c‖ ≤ ‖critical j c‖ := by
    linarith only [m,h.offset,norm_nonneg (critical j c)]
  have l : K ≤ 1024*K := by linarith only [k]
  have r : Branch c n (gap i j) K (sqsize c c i) := by
    obtain ⟨z,o,p⟩ := h.zero
    exact ⟨h.positive,by linarith only [k],h.short,
      h.univalent.mono (ball_subset_ball (mul_le_mul_of_nonneg_right l h.positive.le)),
      z,o,(mul_le_mul_of_nonneg_right l dist_nonneg).trans_lt p⟩
  refine ⟨⟨a.lt,a.stop,r,?_,?_,fun _ p _ x y ↦ t.omits v u.le a p x y⟩,d,?_,e⟩
  · rw [sqsize,sqsize,← critical_eq,← critical_eq]
    linarith only [d,sq_nonneg ‖critical j c‖]
  · rw [← critical_eq]
    linarith only [e,norm_nonneg (critical j c)]
  linarith only [h.derivative w' rfl g,norm_nonneg (dyn c (j+1))]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
