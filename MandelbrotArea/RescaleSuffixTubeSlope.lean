module

public import MandelbrotArea.RescaleSuffixTubeFirst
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
# One uniform weighted derivative estimate for truncated suffix minima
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

public lemma radial (b : 1 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ {c : ℂ} {n k i : ℕ} {d : ℝ}, c ∈ exceptional →
      Shielded c n B → 0 < d → ‖critical n c‖ ≤ d^2 → Excursion c n k d →
      i < k → RootRing.Suffix c k i 1 →
      ‖dyn c i‖^2*‖critical n c‖^3 ≤ A*‖critical i c‖ := by
  obtain ⟨M,v,H⟩ := FoldScale.uniform b
  let Q := (10^120*(128*(B*scaleCost)*B*1))^2
  let K := (4*Gap.price*M)^2
  have u := one_pos.trans_le scale_one
  have L := Gap.price_pos
  have g : 0 < Q := by unfold Q;positivity
  have a : 0 < K := by unfold K;positivity
  refine ⟨max (Q*(B*scaleCost)) (2*K),lt_max_of_lt_left (by positivity),?_⟩
  intro c n k i d s h p e w l z
  have t := l.trans_le w.1
  have C := PhaseHull.standard s.2 b h
  rcases alternative w l z with y|y
  · have j := C.floor s.2 t.le
    rw [Real.sqrt_sq (norm_nonneg _)] at j
    have r : ‖critical n c‖ ≤ B*scaleCost*‖critical i c‖ := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at j
      linarith only [j]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have F : ‖dyn c i‖^2*‖critical n c‖^2 ≤ Q := C.suffix s.2 t y
    linarith only [mul_le_mul_of_nonneg_right F (norm_nonneg (critical n c)),
      mul_le_mul_of_nonneg_left r g.le]
  have F : d*‖dyn c i‖*‖critical n c‖ ≤ (4*Gap.price*M)*‖critical i c‖ := by
    linarith only [mul_le_mul_of_nonneg_right (relative s.2 p y t) (norm_nonneg (critical n c)),
      mul_le_mul_of_nonneg_left (H s.2 h).2
        (show 0 ≤ 4*Gap.price*‖critical i c‖ by positivity)]
  have G := pow_le_pow_left₀ (by positivity) F 2
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  unfold K
  linarith only [G,mul_le_mul_of_nonneg_right e
    (show 0 ≤ ‖dyn c i‖^2*‖critical n c‖^2 by positivity),
    mul_le_mul_of_nonneg_left (critical_bound s.1 i)
      (show 0 ≤ (4*Gap.price*M)^2*‖critical i c‖ by positivity)]

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
