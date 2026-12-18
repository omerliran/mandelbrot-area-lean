module

public import MandelbrotArea.RescaleReciprocalMotion
public import MandelbrotArea.RescaleNearbyGuided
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
# An inverse through the critical value excludes short suffixes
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

open Ramified.Landing.FullPull.Gap

/-- A point that will reach zero cannot enter the prefix chart. -/
public lemma avoid (h : Pullback c (critical n c) n R f)
    (e : i+j < n) (t : (quad c)^[j] z = 0) :
    z ∉ ((quad c)^[i] ∘ f) '' disk := by
  rintro ⟨v,a,rfl⟩
  have H := Backward.through h (Nat.sub_le n (i+j))
  rw [show n-(n-(i+j))=i+j by omega] at H
  apply Backward.omit_origin H (Nat.sub_pos_of_lt e)
  refine ⟨v,a,?_⟩
  rw [comp_apply,Nat.add_comm,iterate_add_apply]
  exact t

public lemma prefix_distance (h : Pullback c (critical n c) n R f)
    (o : f 0 = c) (e : i+j < n) (t : (quad c)^[j] z = 0) :
    ‖dyn c i‖ * ‖deriv f 0‖ ≤ 4*dist (critical i c) z := by
  have q := (prefix_sheet h (i:=i) (by omega)).quarter (avoid h e t)
  rwa [origin_slope h o,comp_apply,o,← critical_eq] at q

public lemma guided_distance (h : Guided c n k b η)
    (e : k+1+j < n) (t : (quad c)^[j] z = 0) :
    η^3*b^2 ≤ 1024 * dist (critical (k+1) c) z := by
  obtain ⟨_,_,H,o,p,_⟩ := h.chart
  linarith only [mul_le_mul_of_nonneg_right h.lower (sq_nonneg b),
    mul_le_mul_of_nonneg_left p (norm_nonneg (dyn c (k+1))),prefix_distance H o e t]

public lemma guided_clearance (h : Guided c n k b η) (e : m < n) :
    ∀ y ∈ zeros c m, b^2/4 ≤ dist y c := by
  rintro y ⟨j,l,t⟩
  linarith only [h.safe (l.trans_lt e) t]

public lemma guided_square (h : Guided c n k b η) :
    ‖critical k c‖^2 ≤ Univalent.stretch (1-η)^2*b^2 := by
  have H := pow_le_pow_left₀ (norm_nonneg _) h.size 2
  rwa [mul_pow] at H

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
