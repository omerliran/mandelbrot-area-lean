module

public import MandelbrotArea.SurgeryRootFloorSwing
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
# Simultaneous control of a finite family by its derivative
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {b : ℕ → ℝ} {S T : ℝ}

/-- A derivative bound relative to the maximum of finitely many
functions gives a common Lipschitz bound on a small closed disk. -/
public theorem family_change {f : ℕ → ℂ → ℂ}
    (p : 0 ≤ R) (t : 0 ≤ L) (u : 2*L*R ≤ 1)
    (s : ∀ i ≤ n, ‖f i c‖ ≤ S)
    (g : ∀ a ∈ closedBall c R, ∀ i ≤ n, DifferentiableAt ℂ (f i) a ∧
      ∀ T, (∀ j ≤ n, ‖f j a‖ ≤ T) → ‖deriv (f i) a‖ ≤ L*T) :
    ∀ a ∈ closedBall c R, ∀ i ≤ n, ‖f i a - f i c‖ ≤ 2*L*S*dist a c := by
  have P (i : ℕ) (e : i ≤ n) : ∃ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
      ‖f i y‖ ≤ ‖f i x‖ := by
    obtain ⟨x,X,H⟩ := (isCompact_closedBall c R).exists_isMaxOn
      ⟨c,mem_closedBall_self p⟩ (f:=fun y ↦ ‖f i y‖)
      (fun z Z ↦ (g z Z i e).1.continuousAt.norm.continuousWithinAt)
    exact ⟨x,X,fun _ z ↦ H z⟩
  choose! w W H using P
  obtain ⟨k,K,Y⟩ := (Finset.range (n+1)).exists_max_image (fun i ↦ ‖f i (w i)‖)
    Finset.nonempty_range_add_one
  let M := ‖f k (w k)‖
  have b : ∀ a ∈ closedBall c R, ∀ i ≤ n, ‖f i a‖ ≤ M := by
    intro a m i l
    exact (H i l _ m).trans (Y i (Finset.mem_range.mpr (Nat.lt_succ_of_le l)))
  have J (a) (h : a ∈ closedBall c R) (i) (l : i ≤ n) :
      ‖f i a - f i c‖ ≤ L*M*dist a c := by
    rw [dist_eq_norm]
    exact (convex_closedBall c R).norm_image_sub_le_of_norm_deriv_le
      (fun z Z ↦ (g z Z i l).1) (fun z Z ↦ (g z Z i l).2 M (b z Z))
      (mem_closedBall_self p) h
  have l := Nat.le_of_lt_succ (Finset.mem_range.mp K)
  have m : 0 ≤ M := norm_nonneg _
  have A : M ≤ 2*S := by
    have D := mul_le_mul_of_nonneg_left (mem_closedBall.mp (W k l)) (mul_nonneg t m)
    have E : M-‖f k c‖ ≤ L*M*dist (w k) c :=
      (norm_sub_norm_le _ _).trans (J _ (W k l) k l)
    linarith only [E,D,s k l,mul_le_mul_of_nonneg_right u m]
  intro a h i j
  exact (J _ h i j).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left A t).trans_eq (by ring)) dist_nonneg)

end
end MandelbrotArea.Periods.Surgery.RootFloor
