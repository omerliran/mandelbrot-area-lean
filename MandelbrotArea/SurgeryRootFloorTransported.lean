module

public import MandelbrotArea.SurgeryRootFloorMatchedMass
public import MandelbrotArea.RimReturnPlaneSeparatorQuietShrink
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
# Comparison of later partial sums at a close pair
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


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

/-- Failure of coverage couples every subsequent partial sum,
including partial sums beyond the original horizon. -/
public theorem transported (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B → i ≤ k → j ≤ k →
      η ≤ ‖dyn c (j+1)‖ → ‖critical i c‖ ≤ T*‖critical k c‖ →
      ‖critical j c‖ ≤ T*‖critical k c‖ →
      dist (critical i c) (critical j c) ≤ δ*‖critical k c‖ →
      ∀ h : ℕ, h+j ≤ k →
        ‖dyn c (i+1)*partialSum c (h+i+1) - dyn c (j+1)*partialSum c (h+j+1)‖ ≤
          ε*weights c k := by
  let C := 256*Rescaling.Span.scaleCost*(T^2*B)^2
  have U := one_pos.trans_le b
  have V := one_pos.trans_le t
  have Y := one_pos.trans_le Rescaling.Span.scale_one
  have p : 0 < C := by unfold C; positivity
  obtain ⟨d,D,H⟩ := paired_sums s f b t (half_pos e)
  obtain ⟨r,P,G⟩ := matched_mass b t g (show 0 < ε/2/C by positivity)
  refine ⟨min d r,lt_min D P,?_⟩
  intro k i j M a l v y z x h w
  have X := x.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have A : ‖dyn c (i+1)*partialSum c (i+1) - dyn c (j+1)*partialSum c (j+1)‖ ≤
      ε/2 * weights c k := by
    rcases lt_trichotomy j i with u|rfl|u
    · exact H M u a z X
    · rw [sub_self,norm_zero]
      exact (mul_pos (half_pos e) (weights_pos _ _)).le
    rw [norm_sub_rev]
    exact H M u l y ((dist_comm _ _).le.trans X)
  have Z := (G s M l v z (x.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))) h w).1
  have Q : ‖dyn c (j+1)‖ ≤ C := PhaseTube.shielded_slope s.exceptional_mem.2
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t) b) (transfer_shield M l z)
  have J : ‖dyn c (j+1)‖*(weights c (h+j)-weights c j) ≤ C*weights c k :=
    mul_le_mul Q ((sub_le_self _ (weights_pos _ _).le).trans (weights_mono c w))
      (sub_nonneg.mpr (weights_mono c (by omega))) p.le
  have W := Z.trans (mul_le_mul_of_nonneg_left J (show 0 ≤ ε/2/C by positivity))
  rw [show ε/2/C*(C*weights c k)=ε/2*weights c k by field_simp] at W
  rw [show dyn c (i+1)*partialSum c (h+i+1) - dyn c (j+1)*partialSum c (h+j+1) =
    (dyn c (i+1)*(partialSum c (h+i+1)-partialSum c (i+1)) -
      dyn c (j+1)*(partialSum c (h+j+1)-partialSum c (j+1))) +
    (dyn c (i+1)*partialSum c (i+1) - dyn c (j+1)*partialSum c (j+1)) by ring]
  exact (norm_add_le _ _).trans ((add_le_add W A).trans_eq (by ring))

end
end MandelbrotArea.Periods.Surgery.RootFloor
