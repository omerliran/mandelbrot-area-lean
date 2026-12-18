module

public import MandelbrotArea.RescalePowerSampleDisk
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
# The model parameter omits the centers of each fixed period when coverage fails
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

public theorem exclude (p : 1 ≤ A) (v : 0 < δ) (w : critical j y ≠ 0) :
    ∃ B r d : ℝ, 1 ≤ B ∧ 0 < r ∧ 0 < d ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A → dist (model n c) y < r →
        ∀ a : ℂ, (1+δ)*dist a c ≤ proximity c n → d ≤ ‖critical j (model n a)‖ := by
  obtain ⟨γ,g,t⟩ := small_step v
  obtain ⟨T,k,Y⟩ := sampling j p g
  have u := norm_pos_iff.mpr w
  let α := ‖critical j y‖/4
  have e : 0 < α := by unfold α; positivity
  obtain ⟨r,q,X⟩ := Metric.continuousAt_iff.mp ((critical_entire j).continuous.continuousAt
    (x:=y)) α e
  obtain ⟨η,m,L⟩ := floor g (one_pos.trans_le k) e
  obtain ⟨B,b,F⟩ := Y (min α (η/2)) (lt_min e (half_pos m))
  refine ⟨B,r,η/2,b,q,half_pos m,?_⟩
  intro c s f
  filter_upwards [F s f] with n V
  intro h z I a J
  have r₀ : 0 < proximity c n/(1+γ) := div_pos (proximity_pos s _) (by positivity)
  have G := V h z
  have Q := margin g t J
  have i : α ≤ ‖sample n j c‖ := by
    have B₀ := (G c (mem_ball_self r₀)).2.2.trans (min_le_left _ _)
    have A₀ := X I
    rw [dist_eq_norm,norm_sub_rev] at A₀
    have a₁ := norm_sub_norm_le (critical j y) (critical j (model n c))
    have a₂ := norm_sub_norm_le (critical j (model n c)) (sample n j c)
    rw [norm_sub_rev] at a₂
    have t₀ : 4*α = ‖critical j y‖ := by unfold α;ring
    linarith only [e,B₀,A₀,a₁,a₂,t₀]
  have H := L (f:=sample n j) r₀ (fun _ _ ↦ sample_analytic _ _ _)
    (fun _ l ↦ (G _ l).1) (fun _ l ↦ (G _ l).2.1) i Q
  have W := (G a (inner r₀ g Q)).2.2.trans (min_le_right _ _)
  linarith only [W,H,norm_sub_norm_le (sample n j a) (critical j (model n a))]

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
