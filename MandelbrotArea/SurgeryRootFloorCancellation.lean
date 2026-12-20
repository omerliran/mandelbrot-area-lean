module

public import MandelbrotArea.SurgeryRootFloorAccumulated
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
# An improved comparison in the presence of cancellation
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

/-- A lower bound on distance to centers using cancellation in the
inverse derivatives. The maximum includes all complex partial sums. -/
public theorem cancellation :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {n : ℕ} {S T : ℝ}, c ∉ attracting →
      (∀ i ≤ n, ‖partialSum c (i+1)‖ ≤ S) → 0 < T →
      S*T*Real.exp T ≤ weights c n →
      ∃ z ∈ zeros c n, T*dist z c ≤ A*weights c n*proximity c n := by
  obtain ⟨K,t,H⟩ := two_bounds
  have p := one_pos.trans_le t
  refine ⟨LastDisk.width*(16*K),one_le_mul_of_one_le_of_one_le width_one
    (show 1 ≤ 16*K by linarith only [t]),?_⟩
  intro c n S T s h u g
  let U := closest c n
  let a := (central U).val
  let m := period U - 1
  have l : m ≤ n := Nat.sub_le_iff_le_add.mpr (closest_spec c n).1
  have e : critical m a = 0 := (central_hit U).hit
  have D : 0 < dist c a := proximity_pos s n
  have o : 1 ≤ S := by simpa [partialSum,dyn,orbit] using h 0 (Nat.zero_le _)
  have q := one_pos.trans_le o
  have f := weights_pos c n
  let r := Real.sqrt (16*K*weights c n*dist c a/T)
  have v : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have V : r^2*T = 16*K*weights c n*dist c a := by
    unfold r
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ u.ne']
  have W : LastDisk.width*(16*K)*weights c n*proximity c n =
      T*(LastDisk.width*r^2) := by
    change LastDisk.width*(16*K)*weights c n*dist c a = _
    linarith only [congrArg (LastDisk.width * ·) V]
  rw [W]
  by_contra! P
  have Q : Clear c (n+1) r :=
    ⟨v,fun i I z Z ↦ lt_of_mul_lt_mul_left (P z ⟨i,Nat.le_of_lt_succ I,Z⟩) u.le⟩
  have J : Clear c m r := ⟨v,fun i I ↦ Q.free i (by omega)⟩
  obtain ⟨b,M,Y⟩ := H s J (S:=S) (fun i I ↦ h i (I.trans l))
  have L : 16*dist c a/r^2*(∑ i ∈ Finset.range (m+1), b i) ≤ T := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos v)]
    have C := M.trans (mul_le_mul_of_nonneg_left (weights_mono c l) p.le)
    linarith only [V,mul_le_mul_of_nonneg_left C D.le]
  have G : 4*(K*S*dist c a)*Real.exp
      (16*dist c a/r^2*(∑ i ∈ Finset.range (m+1), b i)) ≤ r^2/4 := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr L) (by positivity))
    apply le_of_mul_le_mul_right _ u
    linarith only [V,mul_le_mul_of_nonneg_left g (mul_pos p D).le]
  have B : S ≤ K*S := le_mul_of_one_le_left q.le t
  obtain ⟨w,A,F⟩ := accumulated (sq_pos_of_pos v) (mul_pos p q) D
    (fun i I ↦ (h i (I.trans l)).trans B) Y G
  have Z := Q.free m (Nat.lt_succ_of_le l) w (A.trans e)
  have N := norm_sub_norm_le (w-c) (partialSum c (m+1)*(a-c))
  rw [norm_mul,← dist_eq_norm,← dist_eq_norm,dist_comm a c] at N
  linarith only [Z,N,F,G,mul_le_mul_of_nonneg_right ((h m l).trans B) D.le,
    mul_le_mul_of_nonneg_right width_one (sq_nonneg r),sq_nonneg r,
    mul_pos (mul_pos p q) D]

end
end MandelbrotArea.Periods.Surgery.RootFloor
