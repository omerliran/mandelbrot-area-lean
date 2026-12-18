module

public import MandelbrotArea.RescaleCircuitShorter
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
# A shorter-period center near every circle, even with same-period competitors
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

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

public theorem short_mesh (b : 1 ≤ A) (e : 0 < ε) (q : ε ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n B →
      ∀ a : ℂ, dist c a = proximity c n → (∃ i ≤ n, critical i a = 0) →
      ∀ r : ℝ, ε*proximity c n ≤ r → r ≤ proximity c n →
        ∃ x : ℂ, (∃ i < n, critical i x = 0) ∧ |dist x a - r| < ε*proximity c n / 2 := by
  have l : 1 ≤ 32/ε := (le_div_iff₀ e).mpr (by linarith)
  obtain ⟨B,k,J⟩ := shorter l b
  refine ⟨B,k,?_⟩
  intro c s f
  filter_upwards [J s f] with n H
  rintro u h a m ⟨i,t,z⟩ r p g
  let D := ε*proximity c n/16
  have w := proximity_pos s.2 n
  have y : 0 < D := by unfold D; positivity
  have M : 2*proximity c n ≤ 32/ε*D := by unfold D; exact le_of_eq (by field_simp;ring)
  have v : ¬ ∀ x ∈ sphere a r, clear x (8*D) n := by
    intro Y
    obtain ⟨S,o,j,x,X,U,V⟩ := circle_at (Nat.le_succ n) y m (by unfold D;linarith only [p,mul_pos e w]) g M Y
    apply H u h (D:=8*D) (by positivity) o j x _ U _ V i t z
    exact X.trans (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
      (by linarith only [y]) (zero_le_one.trans l)))
  unfold clear at v
  push Not at v
  obtain ⟨x,i,y',g',l',k',e'⟩ := v
  refine ⟨y',⟨l',k',e'⟩,?_⟩
  rw [← mem_sphere.mp i]
  apply (abs_dist_sub_le _ _ _).trans_lt
  have m := mem_ball.mp g'
  unfold D at m
  linarith only [m,dist_comm y' x]

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
