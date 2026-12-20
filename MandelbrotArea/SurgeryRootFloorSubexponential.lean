module

public import MandelbrotArea.SurgeryRootFloorRate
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
# Coverage from fast recurrence without a scale hypothesis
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

/-- At a parameter missed by coverage, a bounded terminal
derivative rules out exponentially fast recurrence. -/
public theorem subexponential (s : c ∈ exceptional) (f : ¬ Ample c)
    (k : 1 ≤ K) (l : 1 < L) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n+1)‖ ≤ K → A < L^n*‖critical n c‖ := by
  obtain ⟨b,h⟩ := pow_unbounded_of_one_lt (16:ℝ) l
  have p : 0 < b := Nat.pos_of_ne_zero fun q ↦ by rw [q,pow_zero] at h; norm_num at h
  obtain ⟨C,u,G⟩ := fraction_rate b p k
  have v : 0 < L := zero_lt_one.trans l
  filter_upwards [G s f,(tendsto_pow_atTop_atTop_of_one_lt l).eventually
    (eventually_gt_atTop (C*A^2))] with n g a e
  change C*A^2 < L^n at a
  have t : (16:ℝ)^(n/b) ≤ L^n := by
    refine (pow_le_pow_left₀ (by norm_num) h.le (n/b)).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ l.le (Nat.mul_div_le n b)
  have r : 1 ≤ C*L^n*‖critical n c‖^2 := (g e).trans (by gcongr)
  by_contra! w
  have d := pow_le_pow_left₀ (by positivity) w 2
  rw [mul_pow] at d
  linarith only [a,mul_le_mul_of_nonneg_left d u.le,
    mul_le_mul_of_nonneg_left r (show 0 ≤ L^n by positivity)]

public theorem rate_coverage (s : c ∈ exceptional) (k : 1 ≤ K) (l : 1 < L)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ L^n*‖critical n c‖ ≤ A) :
    Ample c := by
  by_contra f
  obtain ⟨_,⟨g,j⟩,y⟩ := (h.and_eventually (subexponential s f k l A)).exists
  exact j.not_gt (y g)

end
end MandelbrotArea.Periods.Surgery.RootFloor
