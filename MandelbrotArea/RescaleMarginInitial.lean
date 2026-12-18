module

public import MandelbrotArea.RescaleShifted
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
# Initial displacements at closer centers
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Schottky Contacts
namespace Margins
variable {D H G T M α β η : ℝ}

/-- A shorter critical value is bounded below on every closed disk
with a fixed margin from all of its zeros. -/
public lemma fixed_lower (s : c ∈ exceptional) (v : 0 < δ) (m : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ {n : ℕ}, m < n → δ ≤ gain c n →
      α ≤ ‖critical m (central (closest c n)).val‖ := by
  let r := proximity c m/(1+δ)
  have p := proximity_pos s.2 m
  have o : 0 < r := by unfold r; positivity
  have e : r < proximity c m := div_lt_self p (by linarith)
  obtain ⟨z,t,h⟩ := (isCompact_closedBall c r).exists_isMinOn
    (nonempty_closedBall.mpr o.le) ((critical_entire m).continuous.norm.continuousOn)
  refine ⟨‖critical m z‖,norm_pos_iff.mpr (gap_clear c m z (closedBall_subset_ball e t)
    m (Nat.lt_succ_self _)),?_⟩
  intro n w g
  apply h
  rw [mem_closedBall,dist_comm]
  change proximity c n ≤ proximity c m/(1+δ)
  rw [le_div_iff₀' (by positivity)]
  rw [gain,le_sub_iff_add_le,le_div_iff₀ (proximity_pos s.2 n),add_comm δ] at g
  exact g.trans (proximity_mono c (by omega))

end Margins

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
