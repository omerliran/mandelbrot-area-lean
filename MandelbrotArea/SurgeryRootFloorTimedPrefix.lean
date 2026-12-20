module

public import MandelbrotArea.SurgeryRootFloorTimedNearest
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
# A simultaneous distance and derivative comparison for shorter prefixes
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

/-- In a shorter prefix, one may allow an explicitly enlarged
distance to obtain a derivative estimate with a power loss. -/
public theorem timed_prefix {t : ℕ} (m : ℕ) (s : NoShort c n) (a : n+1 ≤ 2^m*t)
    (b : j < t) : ∃ i < t, i ≤ n ∧
      dist (critical i c) (critical n c) ≤
        ((2:ℝ)^m-1)*dist (critical j c) (critical n c) ∧
      timed c i ≤ 36^m*timed c n := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero,one_mul] at a
    exact ⟨n,by omega,le_rfl,by simp,by simp⟩
  | succ m ih =>
    have P : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    have Q : 1 ≤ (36:ℝ)^m := one_le_pow₀ (by norm_num)
    have U : 1 ≤ (2:ℝ)^(m+1)-1 := by rw [pow_succ]; linarith only [P]
    have V : 36 ≤ (36:ℝ)^(m+1) := by rw [pow_succ]; linarith only [Q]
    by_cases h : n < t
    · refine ⟨n,h,le_rfl,?_,le_mul_of_one_le_left (timed_nonneg ..) (by linarith only [V])⟩
      rw [dist_self]
      exact mul_nonneg (zero_le_one.trans U) dist_nonneg
    obtain ⟨k,Y⟩ := Visits.nearest c n
      (show 0 < max t ((n+1)/2) by omega)
    have e : max t ((n+1)/2) ≤ n := by omega
    have y := Y.1
    have B := timed_nearest s Y (le_max_right ..) e
    have G := Y.2 j (b.trans_le (le_max_left ..))
    by_cases f : k < t
    · exact ⟨k,f,by omega,G.trans (le_mul_of_one_le_left dist_nonneg U),
        B.trans (mul_le_mul_of_nonneg_right V (timed_nonneg ..))⟩
    rw [pow_succ',mul_assoc] at a
    obtain ⟨i,d,_,g,q⟩ := ih (s.weaken (show k ≤ n by omega)) (by omega)
    refine ⟨i,d,by omega,?_,?_⟩
    · have H : dist (critical j c) (critical k c) ≤ 2*dist (critical j c) (critical n c) := by
        linarith only [G,dist_triangle_right (critical j c) (critical k c) (critical n c)]
      rw [pow_succ]
      linarith only [G,g,mul_le_mul_of_nonneg_left H (sub_nonneg.mpr P),
        dist_triangle (critical i c) (critical k c) (critical n c)]
    rw [pow_succ,mul_assoc]
    exact q.trans (mul_le_mul_of_nonneg_left B (by positivity))

end
end MandelbrotArea.Periods.Surgery.RootFloor
