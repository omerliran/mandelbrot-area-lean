module

public import MandelbrotArea.SurgeryRootFloorLongSample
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
# Including the weight of the very last visit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}

/-- A weak final derivative has an earlier comparison at the same
scale, even if the cutoff stops immediately after the visit. -/
public lemma terminal (s : c ∉ attracting) (n : ℕ) :
    ‖dyn c (n+1)‖⁻¹ ≤ 512 ∨
    ∃ i < n, ‖critical i c‖ ≤ 1002*‖critical n c‖ ∧
      ‖dyn c (n+1)‖⁻¹ ≤ 8016*‖dyn c (i+1)‖⁻¹ := by
  have p := norm_pos_iff.mpr (no_short_of_out s (n+1)).nonzero
  by_cases h : Contacts.Deep c n 1000
  · left
    have G := Rescaling.Span.Motion.floor s h
    rw [Rescaling.Span.Powers.model,norm_mul] at G
    rw [inv_le_iff_one_le_mul₀ p,Rescaling.critical_step]
    linarith only [G]
  right
  unfold Contacts.Deep at h
  push Not at h
  obtain ⟨j,l,g⟩ := h
  obtain ⟨i,I⟩ := nearest c n (by omega : 0 < n)
  have M := I.2 j l
  rw [dist_eq_norm,dist_eq_norm] at M
  have X : ‖critical i c‖ ≤ 1002*‖critical n c‖ := by
    linarith only [M,norm_sub_norm_le (critical i c) (critical n c),
      norm_sub_le (critical j c) (critical n c),g]
  have D := QuadTransfer.Bands.Test.Lift.Moment.close s I
  refine ⟨i,I.1,X,?_⟩
  have q := norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ p q,
    Rescaling.critical_step,Rescaling.critical_step]
  linarith only [mul_le_mul X D (norm_nonneg _) (by positivity)]

public theorem Sample.complete (h : Sample c m r) (s : c ∉ attracting)
    (v : 1002*‖critical n c‖ ≤ r) {I : Finset ℕ}
    (u : ∀ i ∈ I, i ≤ n ∧ 1002*‖critical i c‖ ≤ r) :
    (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹)*weights c m ≤ 16034*weights c n := by
  have e : ‖critical n c‖ ≤ r := by linarith only [v,norm_nonneg (critical n c)]
  have F := h.occupation (I:=I.erase n) s e (by
    intro i X
    obtain ⟨Y,J⟩ := Finset.mem_erase.mp X
    obtain ⟨l,t⟩ := u i J
    exact ⟨lt_of_le_of_ne l Y,by linarith only [t,norm_nonneg (critical i c)]⟩)
  by_cases y : n ∈ I
  · have D : ‖dyn c (n+1)‖⁻¹*weights c m ≤ 16032*weights c n := by
      rcases terminal s n with H|⟨j,J,g,G⟩
      · exact mul_le_mul (by linarith only [H]) (weights_mono c (h.before _ e))
          (weights_pos _ _).le (by norm_num)
      have V := h.occupation (I:={j}) s e
        (fun i t ↦ by
          obtain rfl := Finset.mem_singleton.mp t
          exact ⟨J,g.trans v⟩)
      rw [Finset.sum_singleton] at V
      linarith only [V,mul_le_mul_of_nonneg_right G (weights_pos c m).le]
    rw [← Finset.sum_erase_add _ _ y,add_mul]
    linarith only [F,D]
  rw [Finset.erase_eq_of_notMem y] at F
  linarith only [F,weights_pos c n]

end
end MandelbrotArea.Periods.Surgery.RootFloor
