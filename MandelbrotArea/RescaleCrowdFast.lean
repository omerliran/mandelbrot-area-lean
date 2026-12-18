module

public import MandelbrotArea.RescaleCrowdSlope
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
# Each root retained in a terminal chain has a fast inverse branch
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

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

@[expose] public def target (c : ℂ) (n : ℕ) (B : ℝ) :=
  ‖critical n c‖ / (B*scaleCost)

@[expose] public def unit (c : ℂ) (n : ℕ) (B : ℝ) :=
  ‖critical n c‖^2/B

public lemma positive (s : c ∉ attracting) (b : 1 ≤ B) (n : ℕ) :
    0 < target c n B ∧ 0 < unit c n B := by
  have p := one_pos.trans_le b
  have q := one_pos.trans_le scale_one
  have t := norm_pos_iff.mpr (LocalSize.no_zero s n)
  unfold target unit
  constructor <;> positivity

public lemma floor (s : c ∉ attracting) (b : 1 ≤ B) (h : Shielded c n B)
    (i : ℕ) (l : i ≤ n) : target c n B ≤ ‖critical i c‖ := by
  have F := (PhaseHull.standard s b h).floor s l
  rw [Real.sqrt_sq (norm_nonneg _)] at F
  unfold target
  rw [show 32*(‖critical n c‖/(32*(B*scaleCost))) = ‖critical n c‖/(B*scaleCost)
    by ring] at F
  exact F

public structure Fast (c x : ℂ) (n : ℕ) (B ε : ℝ) : Prop where
  root : (quad c)^[n] x = 0
  lower : 1 ≤ 4*scaleCost*ε*‖critical n c‖*‖mulAt c x n‖
  inverse : ∃ g, Expansion.Pullback c 0 n (target c n B) g ∧ g 0 = x ∧
    ‖deriv g 0‖ ≤ 4*(ε*unit c n B)

public theorem fast (s : c ∉ attracting) (b : 1 ≤ B) (h : Shielded c n B)
    (w : (quad c)^[n] x = 0)
    (r : paired {z | (quad c)^[n] z = 0} (ε*unit c n B) x) : Fast c x n B ε := by
  obtain ⟨k,F⟩ := pair (positive s b n).1 (fun i l ↦ floor s b h i l.le) w r
  refine ⟨w,?_,F⟩
  have t := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have p := one_pos.trans_le b
  have q := one_pos.trans_le scale_one
  unfold target unit at k
  field_simp at k
  linarith only [k]

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
