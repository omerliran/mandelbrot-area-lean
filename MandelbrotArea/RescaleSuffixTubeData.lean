module

public import MandelbrotArea.RescaleSuffixTubeLog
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
# A truncated derivative hypothesis for use along paths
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

/-- Only minima through the cutoff k have to be checked. -/
public structure Control (c : ℂ) (k : ℕ) (r B A : ℝ) : Prop where
  pos : 0 < r
  clean : ∃ D : ℝ, PhaseTube.Scale c k (r^2) B D
  minimum : ∀ i < k, RootRing.Suffix c k i 1 →
    ‖dyn c i‖^2*r^3 ≤ A*‖critical i c‖

public theorem control (b : 1 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ {c : ℂ} {n k : ℕ} {d : ℝ}, c ∈ exceptional →
      Shielded c n B → 0 < d → ‖critical n c‖ ≤ d^2 → Excursion c n k d →
      Control c k ‖critical n c‖ B A := by
  obtain ⟨A,a,H⟩ := radial b
  refine ⟨A,a,?_⟩
  intro c n k d s h p t e
  refine ⟨norm_pos_iff.mpr (LocalSize.no_zero s.2 n),?_,fun _ ↦ H s h p t e⟩
  have W := PhaseHull.standard s.2 b h
  refine ⟨max 1 (‖critical k c‖^2/‖critical n c‖^2),W.pos,b,le_max_left _ _,?_,
    (div_le_iff₀ W.pos).mp (le_max_right _ _)⟩
  rintro z ⟨i,l,j⟩
  exact W.safe z ⟨i,l.trans e.1,j⟩

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
