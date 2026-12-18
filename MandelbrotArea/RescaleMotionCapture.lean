module

public import MandelbrotArea.RescaleMotionScale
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
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Boundedness from a disk about the rescaled critical value
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Motion
variable {S D : Set ℂ}

open Powers

public lemma error (p : 0 < ‖dyn c n‖) (q : 128 < T) (d : 0 < ε)
    (v : ‖dyn c (n+1)‖ ≤ 2*T)
    (s : ∀ i < n, 1000*T ≤ ‖critical i c‖ * ‖dyn c n‖)
    (u : 3*128 ≤ ε*T) (x : ℂ) (a : ‖x‖ ≤ 128) :
    ‖lift c n x - x‖ ≤ ε*128 := by
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  rw [norm_pow] at a
  have e := mul_div_cancel₀ z (norm_pos_iff.mp p)
  have h := (Shape.scaled p (by linarith only [q]) d v s
    (congrArg norm e).le (a.trans_lt q) (by linarith only [a,u])).1
  rw [e,iterate_succ_apply,quad,div_pow] at h
  rw [lift,model,sub_right_comm]
  exact h.trans (mul_le_mul_of_nonneg_left a d.le)

/-- Interior parameters of the limiting quadratic family persist for all times.
The perturbation need only be estimated on the disk of radius 128. -/
public theorem capture (d : 0 < δ) (l : δ < 1) :
    ∃ T : ℝ, 128 < T ∧ ∀ {c : ℂ} {n : ℕ}, 0 < ‖dyn c n‖ → ‖dyn c (n+1)‖ ≤ 2*T →
      (∀ i < n, 1000*T ≤ ‖critical i c‖ * ‖dyn c n‖) →
      closedBall (model n c) (16*δ) ⊆ MandelbrotArea.M → c ∈ MandelbrotArea.M := by
  let ε := δ/1024
  have e : 0 < ε := by unfold ε; positivity
  let T := 129 + (3*128)/ε
  have q : 128 < T := by unfold T; linarith only [show 0 < 3*128/ε by positivity]
  refine ⟨T,q,?_⟩
  intro c n p v s h
  apply confined p
  intro j
  rw [← coordinates (norm_pos_iff.mp p)]
  have r : ‖(δ:ℂ)‖ = δ := by rw [Complex.norm_real,Real.norm_of_nonneg d.le]
  apply stable (analytic _ _) (t:=(δ:ℂ)) (by rwa [r]) (by rwa [r]) _ (by rwa [r])
  intro z a
  rw [r,show δ/8 = ε*128 by unfold ε; ring]
  exact error p q e v s ((div_le_iff₀' e).mp (by unfold T; linarith)) _ a

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
