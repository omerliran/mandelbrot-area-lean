module

public import MandelbrotArea.SurgeryRootFloorForwardCoverage
public import MandelbrotArea.SurgeryRootFloorTimedPrefix
public import MandelbrotArea.SurgeryRootFloorHalfCount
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
# Testing just the visits below a time-dependent derivative threshold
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

/-- For a fraction of the orbit it suffices to exclude large
changes in both position and time-weighted derivative at once. -/
public lemma timed_test (m : ℕ) (v : NoShort c n) (b : n+1 ≤ 2^m*t)
    (p : 1 ≤ T)
    (a : ∀ i < t, timed c i ≤ 36^m*timed c n →
      (2:ℝ)^m*(T+1)*‖critical n c‖ < ‖critical i c‖) :
    ∀ j < t, T*‖critical n c‖ < ‖critical j c‖ := by
  intro j y
  by_contra! h
  obtain ⟨i,e,_,d,u⟩ := timed_prefix m v b y
  rw [dist_eq_norm,dist_eq_norm] at d
  have G : ‖critical j c-critical n c‖ ≤ (T+1)*‖critical n c‖ := by
    linarith only [h,norm_sub_le (critical j c) (critical n c)]
  have H := mul_le_mul_of_nonneg_left G (sub_nonneg.mpr
    (one_le_pow₀ (n:=m) (by norm_num : (1:ℝ) ≤ 2)))
  linarith only [H,d,a i e u,mul_nonneg (zero_le_one.trans p) (norm_nonneg (critical n c)),
    norm_le_norm_sub_add (critical i c) (critical n c)]

public theorem timed_coverage (m : ℕ) (k : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ ∃ t : ℕ, n+1 ≤ 2^m*t ∧
        ∀ i < t, timed c i ≤ 36^m*timed c n →
          C*‖critical n c‖ < ‖critical i c‖) → Ample c := by
  obtain ⟨T,p,H⟩ := forward_coverage (2^m) k
  refine ⟨2^m*(T+1),one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (by linarith only [p]),?_⟩
  intro c s g
  apply H s
  apply g.mono
  rintro n ⟨x,t,b,a⟩
  exact ⟨x,t,b,timed_test m (no_short_of_out s n) b p a⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
