module

public import MandelbrotArea.RescaleRetreatSmall
public import MandelbrotArea.RimReturnGapChronologyPassage
public import MandelbrotArea.RimReturnGapFoldBound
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
# Control of tangents before a long final excursion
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

/-- The index k may vary with the return. -/
@[expose] public def Excursion (c : ℂ) (n k : ℕ) (d : ℝ) : Prop :=
  k ≤ n ∧ ∀ j, k ≤ j → j < n → ‖critical n c‖+d ≤ ‖critical j c‖

public theorem relative (s : c ∉ attracting) (p : 0 < d) (h : Excursion c n i d)
    (u : i < n) :
    d*‖dyn c i‖ ≤ 4*Gap.price*‖critical i c‖*‖dyn c n‖ := by
  obtain ⟨g,G,D⟩ := Chronology.passes s p h.1 h.2
  have L : ‖deriv g 0‖ ≤ 4*‖critical i c‖ := by
    by_contra! k
    have m : (0:ℂ) ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [mem_ball,G.base,dist_zero_left]
      linarith only [k]
    obtain ⟨x,y,z⟩ := koebe_quarter G.ana G.inj m
    exact G.avoids y (show 0 < n-i by omega) z
  have U := mul_le_mul_of_nonneg_right D (FoldScale.weight_nonneg c i g)
  rw [mul_right_comm _ Gap.price,G.final_slope,FoldScale.weight,← mul_div_assoc,
    div_le_iff₀ G.positive] at U
  have a := Gap.price_pos
  linarith only [U,mul_le_mul_of_nonneg_left L
    (show 0 ≤ ‖dyn c n‖*Gap.price by positivity)]

/-- A radial minimum taken only up to k either remains a minimum
or already starts a final excursion to n. -/
public lemma alternative (h : Excursion c n k d) (l : i < k) (a : RootRing.Suffix c k i 1) :
    RootRing.Suffix c n i 1 ∨ Excursion c n i d := by
  rcases lt_or_ge ‖critical i c‖ (‖critical n c‖+d) with w|w
  · left
    intro j u v
    rcases lt_or_ge j k with t|t
    · exact a j u t
    rw [one_mul]
    exact w.trans_le (h.2 _ t v)
  right
  refine ⟨l.le.trans h.1,?_⟩
  intro j v e
  rcases lt_or_ge j k with t|t
  · rcases v.eq_or_lt with rfl|x
    · exact w
    have F := a j x t
    rw [one_mul] at F
    exact w.trans F.le
  exact h.2 j t e

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
