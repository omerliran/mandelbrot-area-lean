module

public import MandelbrotArea.SurgeryRootFloorCancellation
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
# The logarithmic gain and a lower bound on complex partial sums
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {S T : ℝ} {b : ℕ → ℝ}

/-- An explicit logarithmic improvement. Taking S to be the largest
norm of a partial sum gives the strongest version. -/
public theorem logarithmic_compare :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {n : ℕ} {S : ℝ}, c ∉ attracting →
      (∀ i ≤ n, ‖partialSum c (i+1)‖ ≤ S) → S ≤ weights c n →
      ∃ z ∈ zeros c n, (1+Real.log (weights c n/S))*dist z c ≤
        K*weights c n*proximity c n := by
  obtain ⟨A,t,H⟩ := cancellation
  refine ⟨2*A,by linarith only [t],?_⟩
  intro c n S s h u
  have o : 1 ≤ S := by simpa [partialSum,dyn,orbit] using h 0 (Nat.zero_le _)
  have p := one_pos.trans_le o
  let y := Real.log (weights c n/S)
  let T := (1+y)/2
  have v : 0 ≤ y := Real.log_nonneg ((one_le_div p).mpr u)
  have q : 0 < T := by unfold T;positivity
  have j : T ≤ Real.exp (y-T) := by
    have U := Real.add_one_le_exp (y-T)
    unfold T at *
    linarith only [U]
  have D : S*T*Real.exp T ≤ weights c n := by
    calc
      _ ≤ S*Real.exp (y-T)*Real.exp T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j p.le) (Real.exp_pos _).le
      _ = weights c n := by
        rw [mul_assoc,← Real.exp_add,sub_add_cancel,show y = Real.log (weights c n/S) from rfl,Real.exp_log (div_pos (weights_pos _ _) p),
          mul_div_cancel₀ _ p.ne']
  obtain ⟨z,X,Y⟩ := H s h q D
  refine ⟨z,X,?_⟩
  change (1+y)*dist z c ≤ _
  unfold T at Y
  linarith only [Y]

open Ramified.Landing.FullPull.Gap

/-- At shielded times with bounded normalized inverse mass at least
one complex partial sum captures a definite fraction of that mass. -/
public theorem noncancellation (b : 1 ≤ B) (v : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      Shielded c n B → weights c n * proximity c n ≤ L*‖critical n c‖^2 →
      ∃ i ≤ n, δ * weights c n < ‖partialSum c (i+1)‖ := by
  obtain ⟨A,a,H⟩ := cancellation
  have u := one_pos.trans_le b
  have p := one_pos.trans_le a
  let T := B*(A*L)+1
  have o : 0 < T := by unfold T;positivity
  refine ⟨(T*Real.exp T)⁻¹,by positivity,?_⟩
  intro c n s h l
  by_contra! J
  have G : ((T*Real.exp T)⁻¹ * weights c n)*T*Real.exp T ≤ weights c n := by
    rw [mul_assoc,inv_mul_eq_div,div_mul_cancel₀ _ (by positivity : T*Real.exp T ≠ 0)]
  obtain ⟨z,⟨i,I,E⟩,Q⟩ := H s J o G
  have N := mul_le_mul_of_nonneg_left (h _ I _ E) o.le
  have R := mul_le_mul_of_nonneg_left l p.le
  have V := mul_le_mul_of_nonneg_left Q u.le
  have P := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s n))
  unfold T at N V
  linarith only [N,V,mul_le_mul_of_nonneg_left R u.le,P]

end
end MandelbrotArea.Periods.Surgery.RootFloor
