module

public import MandelbrotArea.SurgeryRootFloorCollar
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
# Logarithmic derivatives throughout the smaller disk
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

/-- On a disk separated from all earlier roots by a fixed gap,
a large logarithmic derivative at w forces a large derivative at c. -/
public theorem collar_speed (t : LastDisk.width ≤ T) (p : 0 < η)
    (Q : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c w : ℂ} {r : ℝ} {n i : ℕ},
      c ∉ attracting → Collar c n T η r → i < n →
      dist w c ≤ (T+3*η)*r^2 → C < r^2*Rescaling.speed c i w →
      Q < ‖deriv ((quad c)^[i]) c‖*r := by
  have t₁ := LastDisk.width_one.trans t
  have t₀ := one_pos.trans_le t₁
  obtain ⟨N,h⟩ := Contacts.capacity (T+3*η) p
  have o : 0 < (T+8)/η := by positivity
  obtain ⟨C,b,F⟩ := PhaseTube.log_bound p (Q^2) (sq_pos_of_pos o) h
  refine ⟨C,b,?_⟩
  intro c w r n i s H l W q
  have u := H.pos
  have e := sq_pos_of_pos u
  let S := closedBall c ((T+3*η)*r^2)
  have x₀ : c ∈ S := mem_closedBall_self (by positivity)
  have w₀ : w ∈ S := mem_closedBall.mpr W
  have J : Growth.Crossing S (η*r^2) c w :=
    Growth.Crossing.convex (convex_closedBall _ _) Subset.rfl (mul_pos p e) x₀ w₀
  by_contra! M
  apply q.not_ge
  unfold Rescaling.speed
  apply F e (fun _ v ↦ mem_closedBall.mp v) x₀ J (iterate_entire c i) _ _ _
  · intro z v y k
    have L := H.lower s l (z:=y)
      (by linarith only [dist_triangle y z c,mem_ball.mp k,mem_closedBall.mp v])
    rw [← mul_pow]
    apply pow_lt_pow_left₀ _ u.le (by decide)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left L o.le)
    rw [← mul_assoc,div_mul_div_cancel₀ (by positivity : η ≠ 0),div_self (by positivity),one_mul]
    linarith only [u]
  · intro z v y k
    rw [(state c y i).2.deriv]
    exact Punctures.unramified fun _ j ↦ H.strict (j.trans l) (by
      linarith only [dist_triangle y z c,mem_ball.mp k,mem_closedBall.mp v,mul_pos p e])
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) M 2

end
end MandelbrotArea.Periods.Surgery.RootFloor
