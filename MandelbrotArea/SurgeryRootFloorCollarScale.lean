module

public import MandelbrotArea.SurgeryRootFloorCollarReturn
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
# Scaling a strict drop to the disk estimate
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

variable {H b α β γ : ℝ}

/-- Normalize the gap and derivative input using the nearest root. -/
public theorem collar_scale (p : 0 < η) (e : η ≤ 1)
    (s : c ∉ attracting) (D : ‖dyn c (n+1)‖ ≤ K)
    (Y : y ∈ zeros c n)
    (G : ∀ i < n, ∀ z, (quad c)^[i] z = 0 → (1+η)*dist y c ≤ dist z c) :
    ∃ x r, (quad c)^[n] x = 0 ∧ dist x c ≤ dist y c ∧
      dist x c ≤ scaleCost*‖critical n c‖^2 ∧
      Collar c n LastDisk.width (η/8) r ∧ dist x c = LastDisk.width*r^2 ∧
      r*‖dyn c n‖ ≤ √scaleCost*K := by
  obtain ⟨x,X,o,L₀,U₀,_⟩ := closest_drop s (by linarith only [p] : 1 < 1+η) Y G
  let r := √(dist x c/LastDisk.width)
  have l := LastDisk.width_one
  have v := one_pos.trans_le l
  have a : 0 < r := Real.sqrt_pos_of_pos (by positivity)
  have b : dist x c = LastDisk.width*r^2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ v.ne']
  refine ⟨x,r,X,L₀,U₀,⟨le_rfl,by linarith only [e],by positivity,a,?_⟩,b,?_⟩
  · intro i u z Z
    apply le_trans _ (G i u z Z)
    apply le_trans _ (mul_le_mul_of_nonneg_left L₀ (by positivity))
    rw [b,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left l p.le]
  have M := root_input le_rfl le_rfl U₀ (r:=√(dist x c)) (by
    rw [Real.sq_sqrt o.le,one_mul,one_mul])
  rw [one_mul,one_mul] at M
  have A : r ≤ √(dist x c) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt o.le,b]
    exact le_mul_of_one_le_left (sq_nonneg _) l
  exact (mul_le_mul_of_nonneg_right A (norm_nonneg _)).trans
    (M.trans (mul_le_mul_of_nonneg_left D (Real.sqrt_nonneg _)))

end
end MandelbrotArea.Periods.Surgery.RootFloor
