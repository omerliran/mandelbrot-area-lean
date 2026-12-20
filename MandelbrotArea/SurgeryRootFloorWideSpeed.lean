module

public import MandelbrotArea.SurgeryRootFloorRecordComponent
public import MandelbrotArea.SurgeryLastDiskShorten
public import MandelbrotArea.RimReturnGapLeapGain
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
# Large logarithmic speed with two different scales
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

/-- If all earlier preimages stay away on the larger scale Qr,
large logarithmic speed on the small scale forces a derivative
proportional to Q. The speed threshold is independent of Q. -/
public theorem wide_speed :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c w : ℂ} {r Q : ℝ} {n i : ℕ},
      c ∉ attracting → 0 < r → 1 ≤ Q → Clear c n (Q*r) → i < n →
      dist w c ≤ 33*r^2 → C < r^2*Rescaling.speed c i w →
      Q < ‖deriv ((quad c)^[i]) c‖*r := by
  obtain ⟨N,h⟩ := Contacts.capacity 64 (by norm_num : (0:ℝ) < 64)
  obtain ⟨C,o,F⟩ := PhaseTube.log_bound (by norm_num : (0:ℝ) < 64) 1 one_pos h
  refine ⟨C,o,?_⟩
  intro c w r Q n i s p t P l W q
  have a := one_pos.trans_le t
  have b : (Q:ℂ) ≠ 0 := by exact_mod_cast a.ne'
  have X : r^2 ≤ (Q*r)^2 := pow_le_pow_left₀ p.le (le_mul_of_one_le_left p.le t) 2
  let S := closedBall c (33*r^2)
  have x₀ : c ∈ S := mem_closedBall_self (by positivity)
  have w₀ : w ∈ S := mem_closedBall.mpr W
  have V (z) (v : z ∈ S) : dist z c ≤ 64*r^2 := by
    linarith only [mem_closedBall.mp v,sq_pos_of_pos p]
  have D : Growth.Crossing S (64*r^2) c w := by
    exact fun _ m j ↦ j c x₀ w w₀ ((dist_comm _ _).trans_le (V _ w₀)) m
  let f := fun z ↦ (quad c)^[i] z / (Q:ℂ)
  have I : AnalyticOnNhd ℂ f univ := fun y m ↦
    (iterate_entire c i y m).div analyticAt_const b
  have B (y) : deriv f y = deriv ((quad c)^[i]) y/(Q:ℂ) :=
    ((state c y i).2.differentiableAt.hasDerivAt.div_const _).deriv
  by_contra! e
  have L : ‖deriv f c‖^2*r^2 ≤ 1 := by
    rw [← mul_pow,B,norm_div,Complex.norm_real,Real.norm_of_nonneg a.le,div_mul_eq_mul_div]
    exact pow_le_one₀ (by positivity) ((div_le_one a).mpr e)
  have Y : r^2*‖deriv f w/f w‖ ≤ C := by
    apply F (sq_pos_of_pos p) V x₀ D I _ _ L
    · intro z v y k
      have u : dist y c ≤ 300*(Q*r)^2 := by
        linarith only [mem_closedBall.mp v,mem_ball.mp k,dist_triangle y z c,X,sq_pos_of_pos p]
      rw [one_mul,show f y = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg a.le]
      apply pow_lt_pow_left₀ _ p.le (by decide)
      rw [lt_div_iff₀ a]
      linarith only [P.lower s l u,mul_pos a p]
    intro z v y k
    have u : dist y c ≤ 1000*(Q*r)^2 := by
      linarith only [mem_closedBall.mp v,mem_ball.mp k,dist_triangle y z c,X,sq_pos_of_pos p]
    rw [B,(state c y i).2.deriv]
    exact div_ne_zero (Punctures.unramified fun _ j ↦ P.strict (j.trans l) u) b
  rw [B,show f w = _ from rfl,div_div_div_cancel_right₀ b] at Y
  exact q.not_ge Y

end
end MandelbrotArea.Periods.Surgery.RootFloor
