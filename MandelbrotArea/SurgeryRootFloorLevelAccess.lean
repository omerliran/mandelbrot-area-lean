module

public import MandelbrotArea.SurgeryRootFloorAccess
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
# Inverse disks at separated closest returns
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}


/-- No extra separation is needed along the rest of the segment
when the early moduli fall short by at most half the target clearance. -/
public theorem level_access (p : 0 < ε) (v : 6*ε ≤ 1)
    (h : ∀ i < t, ‖critical n c‖ ≤ ‖critical i c‖+2*(ε*‖critical n c‖))
    (e : ∀ i < t, 4*(ε*‖critical n c‖) ≤ dist (critical i c) (critical n c)) :
    Access c n t ε := by
  refine straight_passage ?_ (fun i l ↦ ?_) e ?_
  · rw [← mul_assoc,one_div,inv_mul_cancel₀ p.ne',one_mul]
  · linarith only [h i l,mul_le_mul_of_nonneg_right v (norm_nonneg (critical n c))]
  · exact fun i l _ _ q ↦ ((h i l).not_gt q).elim

/-- A closest approach with a separated initial fraction gives
a relative inverse disk, with no upper bound on the derivative. -/
public theorem record_inverse (b : ℕ) (p : 0 < ε) (v : 6*ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {c : ℂ} {n t : ℕ}, c ∉ attracting → n+1 ≤ b*t →
      (∀ i < n, ‖critical n c‖ ≤ ‖critical i c‖) → t ≤ n →
      (∀ i < t, 4*(ε*‖critical n c‖) ≤ dist (critical i c) (critical n c)) →
      Backward.Inverse c (critical n c) c n (δ*‖critical n c‖) := by
  obtain ⟨δ,u,w,H⟩ := passage_inverse b (1/ε) one_pos le_rfl
  have a : ε ≤ 1 := by linarith
  refine ⟨δ*ε,mul_pos u p,(mul_le_of_le_one_right u.le a).trans (by linarith only [w]),?_⟩
  intro c n t s I h M e
  have x := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have y := mul_pos p x
  rw [mul_assoc δ]
  refine H s y (I.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    (level_access p v (fun i l ↦ ?_) e) ?_
  · linarith only [h i (l.trans_le M),y]
  intro i _ l
  rw [one_mul]
  exact (mul_le_of_le_one_left x.le a).trans (h i (by omega))

end
end MandelbrotArea.Periods.Surgery.RootFloor
