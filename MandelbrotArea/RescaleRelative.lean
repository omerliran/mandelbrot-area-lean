module

public import MandelbrotArea.RescaleRatio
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
# Moving the relative size of an orbit and an earlier preimage
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Schottky
variable {D H M : ℝ} {Y Z : ℂ → ℂ}

/-- Simultaneous upper bounds for a ratio and its reciprocal,
transported between two marked points. -/
public structure Relative (K A d r b s : ℝ) : Prop where
  upper : d ≤ K*r → b ≤ A*s
  lower : r ≤ K*d → s ≤ A*b

public lemma Relative.trans {z t : ℝ} (a : Relative K A d r b s)
    (v : Relative A M b s z t) : Relative K M d r z t :=
  ⟨v.upper ∘ a.upper,v.lower ∘ a.lower⟩

public theorem carry (h : Core c R r D H) (u : x ∈ closedBall c r)
    (v : y ∈ closedBall c r) (k : 1 ≤ K) (e : AnalyticOnNhd ℂ f (ball c R))
    (b : AnalyticOnNhd ℂ g (ball c R))
    (z : ∀ t ∈ ball c R, f t ≠ 0) (a : ∀ t ∈ ball c R, g t ≠ 0)
    (l : ∀ t ∈ ball c R, f t ≠ g t) :
    Relative K (Punctures.cost H K) ‖f x‖ ‖g x‖ ‖f y‖ ‖g y‖ := by
  have w : Omits (fun t ↦ f t/g t) c R :=
    ⟨fun t m ↦ (e _ m).div (b _ m) (a t m),fun t m ↦ div_ne_zero (z t m) (a t m),
      fun t m d ↦ l t m ((div_eq_one_iff_eq (a t m)).mp d)⟩
  constructor
  · intro p
    have d := h.apply u v w k (by
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (a _ (h.inside u)))]
      exact p)
    rwa [norm_div,div_le_iff₀ (norm_pos_iff.mpr (a _ (h.inside v)))] at d
  intro p
  have d := h.apply u v w.inv k (by
    rw [inv_div,norm_div,div_le_iff₀ (norm_pos_iff.mpr (z _ (h.inside u)))]
    exact p)
  rwa [inv_div,norm_div,div_le_iff₀ (norm_pos_iff.mpr (z _ (h.inside v)))] at d

public lemma analytic_iterates (e : AnalyticOnNhd ℂ f U) (b : AnalyticOnNhd ℂ g U) (i : ℕ) :
    AnalyticOnNhd ℂ (fun t ↦ (quad (f t))^[i] (g t)) U := by
  induction i with
  | zero => exact b
  | succ i ih =>
    simp only [iterate_succ_apply',quad]
    exact (ih.fun_pow 2).fun_add e

public theorem carry_orbit (h : Core c R r D H) (u : x ∈ closedBall c r)
    (v : y ∈ closedBall c r) (k : 1 ≤ K) (e : AnalyticOnNhd ℂ f (ball c R))
    (b : AnalyticOnNhd ℂ g (ball c R)) (m : AnalyticOnNhd ℂ Y (ball c R))
    (p : ∀ t ∈ ball c R, ∀ j < n, (quad (f t))^[j] (g t) ≠ 0)
    (a : ∀ t ∈ ball c R, Y t ≠ f t)
    (o : ∀ t ∈ ball c R, (quad (f t))^[q] (Y t) = 0) (l : i+1+q < n) :
    Relative K (Punctures.cost H K) (sqsize (f x) (g x) i) (dist (Y x) (f x))
      (sqsize (f y) (g y) i) (dist (Y y) (f y)) := by
  rw [sqsize,sqsize,← norm_pow,← norm_pow,dist_eq_norm,dist_eq_norm]
  apply carry h u v k ((analytic_iterates e b i).fun_pow 2) (m.fun_sub e)
    (fun t v ↦ pow_ne_zero _ (p t v _ (by omega))) (fun t v ↦ sub_ne_zero.mpr (a t v))
  intro t r s
  apply p t r _ l
  rw [Nat.add_comm,iterate_add_apply,iterate_succ_apply',quad,s,sub_add_cancel]
  exact o t r

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
