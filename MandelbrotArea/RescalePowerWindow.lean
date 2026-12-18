module

public import MandelbrotArea.RescalePowerBarrier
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
# Cumulative changes in nearest center distance through a multiple of a deep period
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

namespace Powers
variable {C U₀ : ℝ}

/-- The cutoff and depth threshold are uniform in the parameter.
The starting distance is measured before the deep return. -/
public theorem multiples (l : 0 < k) (p : 1 ≤ A) (v : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A →
        proximity c (n-1) < (1+δ)*proximity c (k*(n+1)-1) := by
  obtain ⟨γ,w,t⟩ := small_step v
  obtain ⟨B,b,F⟩ := barrier k p w
  obtain ⟨K,h,G⟩ := Contacts.necessary w
  refine ⟨max B K,b.trans (le_max_left _ _),?_⟩
  intro c s f
  filter_upwards [F s f,(tendsto_add_atTop_nat 1).eventually
    (G s f (one_pos.trans_le p))] with n u y
  intro d e
  have g : gain c n < γ := by
    by_contra! a
    obtain ⟨r,i⟩ := gap_at_gain s (w.trans_le a)
    apply y e _ (closest c n) r (i.weaken a)
    rw [Nat.add_sub_cancel]
    exact weaker d (le_max_right _ _)
  apply combine s w t g
  let H := closest c (k*(n+1)-1)
  have Q : 0 < k*(n+1) := Nat.mul_pos l (Nat.succ_pos _)
  have J : period H ≤ k*(n+1) := (closest_spec c _).1.trans_eq (Nat.sub_add_cancel Q)
  have I : period H-1 < k*(n+1) := by have := period_pos H;omega
  have m := u (weaker d (le_max_left _ _)) e _ _ I (central_hit H).hit
  rwa [dist_comm] at m

public theorem coverage (s : c ∉ attracting) (l : 0 < k) (p : 1 ≤ A) (v : 0 < δ)
    (h : ∀ B : ℝ, 1 ≤ B → ∃ᶠ n in atTop,
      Contacts.Deep c n B ∧ ‖dyn c (n+1)‖ ≤ A ∧
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1)) : Ample c := by
  by_contra f
  obtain ⟨B,b,F⟩ := multiples l p v
  obtain ⟨_,⟨d,t,y⟩,g⟩ := ((h B b).and_eventually (F s f)).exists
  exact (g d t).not_ge y

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
