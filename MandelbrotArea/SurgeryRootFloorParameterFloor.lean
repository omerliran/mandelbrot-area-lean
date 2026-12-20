module

public import MandelbrotArea.SurgeryRootFloorCoverage
public import MandelbrotArea.RimReturnPlaneSeparatorModulus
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
# Uniform lower bounds for all earlier orbit values in a parameter disk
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

public theorem parameter_floor (b : 1 ≤ B) :
    ∃ L K : ℝ, 1 ≤ L ∧ 1 ≤ K ∧ ∀ {c : ℂ} {k : ℕ},
      c ∉ attracting → Shielded c k B →
      ∀ a ∈ closedBall c (‖critical k c‖^2/(K*weights c k)), ∀ i ≤ k,
        ‖critical k c‖/L ≤ ‖critical i a‖ := by
  obtain ⟨A,u,H⟩ := lift_weight
  let L := LastDisk.width*B+1
  have w := one_le_mul_of_one_le_of_one_le width_one b
  have o : 1 ≤ L := by unfold L;linarith only [w]
  have p := one_pos.trans_le o
  have f : LastDisk.width*B < L^2 := by
    apply lt_of_lt_of_le _ (le_self_pow₀ o (by norm_num : 2 ≠ 0))
    unfold L
    linarith
  refine ⟨L,4*A*L^2,o,one_le_mul_of_one_le_of_one_le
    (by linarith only [u]) (one_le_pow₀ o),?_⟩
  intro c k s h a Y i I
  have V := norm_pos_iff.mpr (LocalSize.no_zero s k)
  have P := div_pos V p
  have q := one_pos.trans_le b
  have J : Clear c (k+1) (‖critical k c‖/L) := by
    refine ⟨P,?_⟩
    intro j l z Z
    apply lt_of_mul_lt_mul_left _ q.le
    rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    have M := mul_le_mul_of_nonneg_right (h j (by omega) z Z) (sq_nonneg L)
    have G := mul_lt_mul_of_pos_right f (sq_pos_of_pos V)
    linarith only [M,G]
  have X := weights_pos c k
  have T := one_pos.trans_le u
  rw [mem_closedBall,dist_comm,le_div_iff₀ (by positivity)] at Y
  have D : A*weights c i*dist c a < (‖critical k c‖/L)^2/2 := by
    rw [div_pow,div_div,lt_div_iff₀ (by positivity)]
    have G := mul_le_mul_of_nonneg_right (weights_mono c I)
      (show 0 ≤ A * L^2 * dist c a by positivity)
    linarith only [G,Y,sq_pos_of_pos V]
  obtain ⟨x,E,Q⟩ := H s ⟨P,fun j l ↦ J.free j (by omega)⟩ D
  have M := J.lower s (Nat.lt_succ_of_le I) (z:=x)
    (by linarith only [Q,D,sq_pos_of_pos P])
  rw [E] at M
  linarith only [M,P]

end
end MandelbrotArea.Periods.Surgery.RootFloor
