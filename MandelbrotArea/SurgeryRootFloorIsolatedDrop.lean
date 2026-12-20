module

public import MandelbrotArea.SurgeryRootFloorClosestDrop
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
# Isolating a root without a derivative record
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

/-- A sufficiently large distance drop compared with the square
of the terminal derivative separates the chosen root even from
all the other roots of its own depth. -/
public theorem isolated_drop :
    ∃ K : ℝ, 1 < K ∧ ∀ {c y : ℂ} {n : ℕ} {T E : ℝ}, c ∉ attracting →
      1 ≤ T → 1 ≤ E → ‖dyn c (n+1)‖ ≤ E → y ∈ zeros c n →
      (∀ i < n, ∀ z, (quad c)^[i] z = 0 → K*T^2*E^2*dist y c ≤ dist z c) →
      ∃ x, (quad c)^[n] x = 0 ∧ dist x c ≤ dist y c ∧
        ∀ i ≤ n, ∀ z, (quad c)^[i] z = 0 → z ≠ x → T*dist x c < dist z c := by
  obtain ⟨A,η,a,p,F⟩ := wide_separation
  let B := max 1 (3/η)
  have b : 1 ≤ B := le_max_left ..
  have u : 3 ≤ η*B := (div_le_iff₀' p).mp (le_max_right ..)
  let K := LastDisk.width*A^2*B^2*scaleCost+1
  have v := one_pos.trans_le a
  have g := one_pos.trans_le b
  have w := one_pos.trans_le width_one
  have o := one_pos.trans_le scale_one
  have k : 1 < K := lt_add_of_pos_left _ (by positivity)
  refine ⟨K,k,?_⟩
  intro c y n T E s t e D Y G
  have l := one_pos.trans_le t
  have m := one_pos.trans_le e
  have J : T < K*T^2*E^2 := by
    have Z : T ≤ T^2 := le_self_pow₀ t (by decide : 2 ≠ 0)
    exact (Z.trans_lt (lt_mul_of_one_lt_left (by positivity) k)).trans_le
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ e))
  have P := t.trans_lt J
  obtain ⟨x,X,d,M,N,_⟩ := closest_drop s P Y G
  have V (i) (h : i < n) (z) (Z : (quad c)^[i] z = 0) :
      K*T^2*E^2*dist x c ≤ dist z c :=
    (mul_le_mul_of_nonneg_left M (zero_le_one.trans P.le)).trans (G i h z Z)
  let r := √(B*T*dist x c)
  let Q := A*√(B*T*scaleCost)*E
  have R : r^2 = B*T*dist x c := Real.sq_sqrt (by positivity)
  have q : 0 < r := Real.sqrt_pos_of_pos (by positivity)
  have L := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b t) scale_one
  have Q₀ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le a (Real.one_le_sqrt.mpr L)) e
  have H : Clear c n (Q*r) := by
    refine ⟨mul_pos (one_pos.trans_le Q₀) q,?_⟩
    intro i h z Z
    apply lt_of_lt_of_le _ (V i h z Z)
    unfold Q K
    rw [mul_pow,R,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [show 0 < T^2*E^2*dist x c by positivity]
  have D₀ : A*r*‖dyn c n‖ ≤ Q := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (root_input t b N R) v.le).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left D
        (Real.sqrt_nonneg _)) v.le).trans_eq (by unfold Q; ring))
  have D₁ : A*‖dyn c (n+1)‖ ≤ Q := by
    apply (mul_le_mul_of_nonneg_left D v.le).trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right v.le (Real.one_le_sqrt.mpr L)) m.le
  have L₀ : dist x c ≤ 32*r^2 := by
    linarith only [R,d,le_mul_of_one_le_left d.le (one_le_mul_of_one_le_of_one_le b t)]
  refine ⟨x,X,M,?_⟩
  intro i h z Z f
  rcases h.eq_or_lt with rfl|h
  · have U := F s q Q₀ H D₀ D₁ X Z L₀ f
    have T₀ := le_mul_of_one_le_left d.le t
    linarith only [U,dist_triangle_right z x c,d,T₀,congrArg (η * ·) R,
      mul_le_mul_of_nonneg_right u (mul_pos l d).le]
  exact (mul_lt_mul_of_pos_right J d).trans_le (V i h z Z)

end
end MandelbrotArea.Periods.Surgery.RootFloor
