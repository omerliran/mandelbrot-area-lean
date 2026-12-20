module

public import MandelbrotArea.SurgeryRootFloorLatePair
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
# Later bounded visits without a recurrence or smallness hypothesis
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

public theorem later_predecessor (k : 1 ≤ K) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c → ∀ t : ℕ,
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n+1)‖ ≤ K →
        ∃ i, t ≤ i ∧ i < n ∧ ‖critical i c‖ ≤ T*‖critical n c‖ ∧
        ‖dyn c i‖ ≤ (27/4)*‖dyn c n‖ ∧ ‖dyn c (i+1)‖ ≤ (27/4)*T*K := by
  obtain ⟨A,D,u,d,H⟩ := predecessor k
  let T := A+1
  have l : 2 ≤ T := by unfold T; linarith only [u]
  refine ⟨T,l,?_⟩
  intro c s f t
  have h : ∀ᶠ n in atTop, ¬ (∃ U : ↑components, period U = n+1 ∧ score c U ≤ D) :=
    not_frequently.mp fun b ↦ f (VariableDisk.repeated d b)
  have P := late_pair (fun i ↦ ‖critical i c‖) (fun i ↦ ‖dyn c i‖)
    (fun i ↦ norm_pos_iff.mpr (LocalSize.no_zero s i))
    (fun i ↦ norm_pos_iff.mpr (no_short_of_out s i).nonzero)
    l (by norm_num : (2:ℝ) ≤ 27/4) t
  filter_upwards [P,h,eventually_gt_atTop 0] with n a v j b
  obtain ⟨i,g,r,y,_⟩ := (H s j b).resolve_left v
  have w : A ≤ T := le_add_of_nonneg_right zero_le_one
  obtain ⟨m,q,p,X,Y⟩ := a ⟨i,g,r.trans (mul_le_mul_of_nonneg_right w (norm_nonneg _)),y⟩
  refine ⟨m,q,p,X,Y,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 27/4*T))
  rw [Rescaling.critical_step,Rescaling.critical_step]
  linarith only [mul_le_mul X Y (norm_nonneg _) (by positivity)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
