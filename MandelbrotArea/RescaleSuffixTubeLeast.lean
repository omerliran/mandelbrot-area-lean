module

public import MandelbrotArea.RescaleSuffixTubeBoth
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
# Choosing the earliest start removes the square-root restriction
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

namespace SuffixTube
open Ramified Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap Univalent
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

/-- The factor does not depend on how far the final excursion stays
from zero. A strict suffix minimum up to the least cutoff is still
a strict suffix minimum up to the full return. -/
public theorem least (b : 1 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ {c : ℂ} {n k : ℕ} {d : ℝ}, c ∉ attracting →
      Shielded c n B → Excursion c n k d →
      ∃ j ≤ k, Excursion c n j d ∧ Control c j ‖critical n c‖ B A := by
  classical
  let Q := (10^120*(128*(B*scaleCost)*B*1))^2
  have u := one_pos.trans_le scale_one
  have g : 0 < Q := by unfold Q;positivity
  refine ⟨Q*(B*scaleCost),by positivity,?_⟩
  intro c n k d s h e
  have y : ∃ j, Excursion c n j d := ⟨_,e⟩
  let j := Nat.find y
  have w : Excursion c n j d := Nat.find_spec y
  have o : j ≤ k := Nat.find_min' y e
  have W := PhaseHull.standard s b h
  refine ⟨j,o,w,norm_pos_iff.mpr (LocalSize.no_zero s n),?_,?_⟩
  · refine ⟨max 1 (‖critical j c‖^2/‖critical n c‖^2),W.pos,b,le_max_left _ _,?_,
      (div_le_iff₀ W.pos).mp (le_max_right _ _)⟩
    rintro z ⟨i,l,m⟩
    exact W.safe z ⟨i,l.trans w.1,m⟩
  intro i l z
  have t := l.trans_le w.1
  have Y := (alternative w l z).resolve_right (Nat.find_min y l)
  have a := W.floor s t.le
  rw [Real.sqrt_sq (norm_nonneg _),← mul_div_assoc,div_le_iff₀ (by positivity)] at a
  have r : ‖critical n c‖ ≤ B*scaleCost*‖critical i c‖ := by linarith only [a]
  have F : ‖dyn c i‖^2*‖critical n c‖^2 ≤ Q := W.suffix s t Y
  linarith only [mul_le_mul_of_nonneg_right F (norm_nonneg (critical n c)),
    mul_le_mul_of_nonneg_left r g.le]

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
