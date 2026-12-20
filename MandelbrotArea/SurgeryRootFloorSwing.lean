module

public import MandelbrotArea.SurgeryRootFloorChain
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Complex cancellation in the parameter derivative
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {b : ℕ → ℝ} {S T : ℝ}

public lemma bend_bound (p : 0 < R) (t : 0 < B)
    (h : ∀ y ∈ ball c R, 1 < B*‖deriv ((quad c)^[i]) y‖) :
    ‖bend c i‖ ≤ 2*B/R := by
  let F := (quad c)^[i]
  let g := (deriv F)⁻¹
  have m (z) (Z : z ∈ ball c R) : deriv F z ≠ 0 ∧ ‖g z‖ < B := by
    have Y : 1 < B * ‖deriv F z‖ := h _ Z
    have J := pos_of_mul_pos_right (one_pos.trans Y) t.le
    refine ⟨norm_pos_iff.mp J,?_⟩
    rw [show g z = (deriv F z)⁻¹ from rfl,norm_inv,← one_div,div_lt_iff₀ J]
    exact Y
  have a : AnalyticOnNhd ℂ g (ball c R) :=
    ((iterate_entire c i).deriv.mono (subset_univ _)).inv fun _ z ↦ (m _ z).1
  have M : MapsTo g (ball c R) (closedBall (g c) (2*B)) := by
    intro y Y
    refine mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans ?_)
    linarith only [(m y Y).2,(m c (mem_ball_self p)).2]
  exact Complex.norm_deriv_le_div_of_mapsTo_ball a.differentiableOn M p

public lemma swing_bound (s : ∀ i ≤ n, ‖partialSum c (i+1)‖ ≤ S) :
    ‖swing c (n+1)-partialSum c (n+1)*bendSum c (n+1)‖ ≤
      3*S*(∑ i ∈ Finset.range (n+1), ‖bend c i‖) := by
  have p := (norm_nonneg _).trans (s n le_rfl)
  have U : ‖swing c (n+1)‖ ≤ 2*S*(∑ i ∈ Finset.range (n+1), ‖bend c i‖) := by
    rw [swing,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i I
    rw [norm_mul]
    have l := Nat.le_of_lt_succ (Finset.mem_range.mp I)
    have h : ‖partialSum c i‖ ≤ S := by
      cases i with
      | zero => simpa [partialSum] using p
      | succ j => exact s j (by omega)
    exact mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (by linarith only [s i l,h])) (norm_nonneg _)
  have L := mul_le_mul (s n le_rfl) (norm_sum_le (Finset.range (n+1)) (bend c))
    (norm_nonneg _) p
  apply (norm_sub_le _ _).trans
  rw [norm_mul,bendSum]
  linarith only [U,L]

end
end MandelbrotArea.Periods.Surgery.RootFloor
