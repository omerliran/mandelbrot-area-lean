module

public import MandelbrotArea.SurgeryRootFloorIsolatedDrop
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
# The actual return at a spatial drop without earlier derivative bounds
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit
variable {G ρ : ℝ}


variable {W U V : ℝ}


open Rescaling Rescaling.Span Punctures.Preimages
open Rescaling.Growth
variable {ι : ℝ}


open Ramified.Landing.FullPull.Gap
open Punctures.Contacts
variable {Q : ℝ} {v : ℂ} {U₀ : ℕ → ℂ → ℂ}

/-- No condition on the earlier derivatives. The root realizing
the drop has a univalent neighborhood on a prescribed scale.
The squared return distance is at most the terminal derivative
times the new distance. -/
public theorem drop_disk :
    ∃ K : ℝ, 1 < K ∧ ∀ {c y : ℂ} {n : ℕ} {T E : ℝ}, c ∉ attracting →
      1 ≤ T → 1 ≤ E → ‖dyn c (n+1)‖ ≤ E → y ∈ zeros c n →
      (∀ i < n, ∀ z, (quad c)^[i] z = 0 → K*T^2*E^2*dist y c ≤ dist z c) →
      1 < 64*‖dyn c (n+1)‖ ∧ ∃ x, (quad c)^[n] x = 0 ∧ dist x c ≤ dist y c ∧
        InjOn ((quad c)^[n]) (ball c (16*T*dist x c)) ∧
        ‖critical n c‖^2 ≤ ‖dyn c (n+1)‖*dist x c := by
  obtain ⟨A,a,H⟩ := isolated_drop
  let B := Rescaling.allowance*(2*32^2)
  have l := Rescaling.allowance_large
  have p : 0 < Rescaling.allowance := by linarith only [l]
  have b : 1 ≤ B := by unfold B; linarith only [l]
  have j := one_pos.trans_le b
  refine ⟨A*B^2,a.trans_le (le_mul_of_one_le_right
    (zero_le_one.trans a.le) (one_le_pow₀ b)),?_⟩
  intro c y n T E s t e D Y G
  have L := one_le_mul_of_one_le_of_one_le b t
  obtain ⟨x,X,M,V⟩ := H s L e D Y (fun i h z Z ↦ by
    rw [mul_pow,← mul_assoc A]; exact G i h z Z)
  have d : 0 < dist x c := dist_pos.mpr fun z ↦ by
    rw [z,← critical_eq] at X
    exact LocalSize.no_zero s n X
  have W : Leap c n B := ⟨x,X,fun i h z Z q ↦
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right j.le t) d.le).trans_lt (V i h z Z q)⟩
  have r := one_pos.trans_le t
  have O : 8*dist x c < 16*T*dist x c :=
    mul_lt_mul_of_pos_right (by linarith only [t]) d
  have I : InjOn ((quad c)^[n]) (ball c (16*T*dist x c)) := by
    refine single_zero s (by positivity) X (le_mul_of_one_le_left d.le
      (by linarith only [t])) ?_
    intro i h z Z u
    have q : z = x := by
      by_contra m
      apply u.not_ge
      refine le_trans ?_ (V i h z Z m).le
      unfold B
      linarith only [mul_pos (mul_pos p r) d]
    refine ⟨h.eq_or_lt.resolve_right (fun v ↦ repeat_excluded s v Z (q.symm ▸ X)),q⟩
  refine ⟨(W.expands s (by norm_num : (32:ℝ) ≤ 32)).1,x,X,M,I,?_⟩
  have J := (physical_growth ((iterate_entire c n).mono (subset_univ _)) I O).1
  rw [X,dist_zero_left,← critical_eq,(state c c n).2.deriv] at J
  change ‖critical n c‖ ≤ 2*dist x c*‖dyn c n‖ at J
  rw [critical_step]
  linarith only [mul_le_mul_of_nonneg_right J (norm_nonneg (critical n c))]

end
end MandelbrotArea.Periods.Surgery.RootFloor
