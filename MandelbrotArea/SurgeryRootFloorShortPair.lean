module

public import MandelbrotArea.SurgeryRootFloorGapSlope
public import MandelbrotArea.SurgeryRootFloorLinkedVisit
public import MandelbrotArea.OrbitPowerReturn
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
# An early critical value from a close pair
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

variable {b t : ℕ}


@[expose] public def pairRadius (b : ℕ) (T K : ℝ) : ℝ :=
  max (3*(1+256*(b:ℝ)^OrbitPower.exponent*(T^2*K))) (16*T)

public theorem short_pair_radius (s : c ∉ attracting) (p : 0 < b)
    (u : i < n) (l : i+1 ≤ b*t) (h : n-i ≤ t) (e : ‖dyn c (n+1)‖ ≤ K)
    (a : ‖critical i c‖ ≤ T*‖critical n c‖) :
    ∃ j < t, ‖critical j c‖ ≤ pairRadius b T K*‖critical n c‖ := by
  have k := (norm_nonneg _).trans e
  let U := 256*(b:ℝ)^OrbitPower.exponent
  let R := 1+U*(T^2*K)
  have w : 0 < U := by unfold U; positivity
  have B : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  unfold pairRadius
  by_contra! no
  have d : R*‖dyn c (i+1)‖ ≤ T^2*K := by
    apply (gap_slope s u B a ?_).trans (mul_le_mul_of_nonneg_left e (sq_nonneg _))
    intro j y
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)).trans
      (no j (y.trans_le h)).le
  have v : U*‖dyn c (i+1)‖ < 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ R by linarith only [B])
    rw [mul_one,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left d w.le).trans_lt (lt_one_add _)
  obtain ⟨j,J,f⟩ := OrbitPower.earlier_fraction (no_short_of_out s _) p v
  have z : j < t := lt_of_not_ge fun y ↦
    (show b*(j+1) < b*t by omega).not_ge (Nat.mul_le_mul_left b (by omega))
  have m := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 16 by norm_num)
  rw [← mul_assoc] at m
  exact (no j z).not_ge (f.le.trans (m.trans (mul_le_mul_of_nonneg_right
    (le_max_right ..) (norm_nonneg _))))

/-- Two comparable visits sufficiently close in time force a
comparable forward visit inside the initial block. -/
public theorem short_pair (b : ℕ) (p : 0 < b) (_k : 1 ≤ K) (q : 1 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {i n t : ℕ}, c ∉ attracting →
      i < n → i+1 ≤ b*t → n-i ≤ t → ‖dyn c (n+1)‖ ≤ K →
      ‖critical i c‖ ≤ T*‖critical n c‖ →
      ∃ j < t, ‖critical j c‖ ≤ C*‖critical n c‖ := by
  refine ⟨pairRadius b T K,le_trans (by linarith only [q] : 1 ≤ 16*T) (le_max_right ..),?_⟩
  intro c i n t s u l h e a
  exact short_pair_radius s p u l h e a

end
end MandelbrotArea.Periods.Surgery.RootFloor
