module

public import MandelbrotArea.RescaleRetreatLow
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
# Arbitrarily fine chains of earlier roots below the first return time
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

namespace Retreat
open Ramified.Landing.FullPull.Gap ClusterPath Growth
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

/-- The allowed step at each normalized radius can be chosen separately. -/
public theorem criterion (b : 1 ≤ B) {φ : ℝ → ℝ}
    (q : ∀ A, 1 ≤ A → 0 < φ A) (u : ∀ A, 1 ≤ A → φ A ≤ 1) :
    Crowd.Criterion B (fun c n L ↦ ∃ A, 1 ≤ A ∧ A ≤ L ∧ Wall c n n B A (φ A)) := by
  constructor
  · rintro _ _ _ _ ⟨A,a,t,h⟩ v
    exact ⟨A,a,t.trans v,h⟩
  intro A a
  obtain ⟨C,t,H⟩ := control b a (q _ a) (u _ a)
  have v := one_pos.trans_le scale_one
  refine ⟨A,1+C*(256*scaleCost*B^2),a,le_add_of_nonneg_right (by positivity),?_⟩
  intro c n s h f z e
  have D := H s h (fun w ↦ f ⟨A,a,le_rfl,w⟩) z e
  have j := PhaseTube.shielded_slope s b h
  rw [critical_step] at j
  have P := dist_triangle ((quad c)^[n] z) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at P
  have K := mul_le_mul_of_nonneg_left j (show 0 ≤ C*‖critical n c‖ by positivity)
  linarith only [P,D,K,show 0 ≤ C*‖critical n c‖^2*‖dyn c n‖ by positivity]

public theorem multiples (l : 0 < k) (b : 1 ≤ B) (p : 0 < δ)
    {φ : ℝ → ℝ} (q : ∀ A, 1 ≤ A → 0 < φ A) (u : ∀ A, 1 ≤ A → φ A ≤ 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ A, 1 ≤ A ∧ A ≤ L ∧ Wall c n n B A (φ A) :=
  (criterion b q u).multiples l b p

public theorem coverage (s : c ∈ exceptional) (l : 0 < k) (b : 1 ≤ B) (p : 0 < δ)
    {φ : ℝ → ℝ} (q : ∀ A, 1 ≤ A → 0 < φ A) (u : ∀ A, 1 ≤ A → φ A ≤ 1)
    (h : ∀ L : ℝ, 1 ≤ L → ∃ᶠ n in atTop, Shielded c n B ∧
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
        ∀ A, 1 ≤ A → A ≤ L → ¬Wall c n n B A (φ A)) : Ample c := by
  by_contra f
  obtain ⟨L,t,F⟩ := multiples l b p q u
  obtain ⟨_,⟨v,y,w⟩,z⟩ := ((h L t).and_eventually (F s f)).exists
  obtain ⟨A,a,g,e⟩ := z v y
  exact w _ a g e

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
