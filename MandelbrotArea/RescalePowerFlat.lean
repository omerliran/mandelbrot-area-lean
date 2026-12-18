module

public import MandelbrotArea.RescalePowerExclude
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
# Rigidity at a boundary parameter of the rescaled quadratic map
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

/-- Once the rescaled parameter is close enough to a limit of
distinct centers, its variation on a fixed inner disk must be small
unless the base parameter satisfies the area coverage inequality. -/
public theorem flat (p : 1 ≤ A) (v : 0 < δ) (e : 0 < ε)
    (x : y ∈ closure centers) (l : y ∉ centers) :
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A → dist (model n c) y < r →
        ∀ a : ℂ, (1+δ)*dist a c ≤ proximity c n → dist (model n a) (model n c) < ε := by
  obtain ⟨γ,g,t⟩ := small_step v
  obtain ⟨L,k,V⟩ := on_inner p g
  obtain ⟨U,w,H⟩ := V 1 le_rfl
  obtain ⟨σ,q,G⟩ := small_near g L e
  obtain ⟨z,⟨j,J⟩,m⟩ := Metric.mem_closure_iff.mp x _ (half_pos q)
  have d : critical j y ≠ 0 := fun a ↦ l ⟨j,a⟩
  obtain ⟨B,r,D,b,u,R,W⟩ := exclude p g d
  refine ⟨max U B,min r (σ/2),w.trans (le_max_left _ _),lt_min u (half_pos q),?_⟩
  intro c s f
  filter_upwards [W s f] with n F
  intro h z₀ X a Y₀
  rw [lt_min_iff] at X
  have N := F (weaker h (le_max_right _ _)) z₀ X.1
  have r₀ : 0 < proximity c n/(1+γ) := div_pos (proximity_pos s _) (by positivity)
  refine G (f:=model n) (z:=z) r₀ (fun _ _ ↦ model_analytic _ _) ?_ ?_ ?_ (margin g t Y₀)
  · intro w y a
    have d₀ := N w (inside g y)
    rw [a,J,norm_zero] at d₀
    exact R.not_ge d₀
  · intro w y
    exact model_size (H s (weaker h (le_max_left _ _)) z₀ (inside g y)).2.2
  linarith only [m,X.2,dist_triangle (model n c) y z]

public theorem boundary (p : 1 ≤ A) (v : 0 < δ) (e : 0 < ε)
    (x : y ∈ frontier MandelbrotArea.M) :
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A → dist (model n c) y < r →
        ∀ a : ℂ, (1+δ)*dist a c ≤ proximity c n → dist (model n a) (model n c) < ε := by
  apply flat p v e (boundary_centers x)
  rintro ⟨j,d⟩
  exact LocalSize.no_zero (frontier_subset x).2 j d

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
