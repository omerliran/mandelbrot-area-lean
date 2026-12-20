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
# Earlier roots after a peak in the smaller disk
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

/-- Transfer of earlier-root exclusion to the suffix. -/
public theorem Collar.suffix (h : Collar c n T η r)
    (q : dist w c ≤ (T+3*η)*r^2)
    (W₀ : Rescaling.Window c n w v U₀ R (1/192))
    (m₀ : 4*π < R)
    (l : 2*(Real.log (Punctures.cost (2*(T+3*η)/η) LastDisk.width)+π) < R)
    (g : j+1+k = n) (z₀ : Rescaling.slope U₀ j = 1) :
    Clear c k ‖(quad c)^[j] c‖ := by
  have t : j < n := by omega
  have p := h.gap
  have u := h.pos
  have b₀ := one_pos.trans_le h.one
  refine ⟨norm_pos_iff.mpr (h.strict t (by rw [dist_self];positivity :
    dist c c < (T+8*η)*r^2)),?_⟩
  intro i a y e
  have b : j+1+i < n := by omega
  have F : y ≠ c := by
    rintro rfl
    exact h.strict (show i < n by omega)
      (by rw [dist_self];positivity : dist y y < (T+8*η)*r^2) e
  have V := W₀.end_free t z₀ (by norm_num)
    (Punctures.cost_one LastDisk.width_one (2*(T+3*η)/η)) m₀ l b e
  have J := Rescaling.carry_orbit (f:=fun _ ↦ c) (g:=id) (Y:=fun _ ↦ y) h.core
    (mem_closedBall_self (by positivity)) (mem_closedBall.mpr q)
    LastDisk.width_one analyticOnNhd_const analyticOnNhd_id analyticOnNhd_const
    (fun _ m _ i ↦ h.strict i (mem_ball.mp m)) (fun _ _ ↦ F) (fun _ _ ↦ e) b
  exact lt_of_not_ge fun d ↦ V.not_ge (J.lower d)

/-- Tail estimates with an adjustable window. -/
public theorem collar_tail (s : c ∉ attracting) (e : (quad c)^[n] w = 0)
    (W₀ : Rescaling.Window c n w v U₀ R (1/192))
    (a : 4*π < R) (b : 2*(Real.log (2*32^2)+π) < R)
    (g : j+1+k = n) (z₀ : Rescaling.slope U₀ j = 1) :
    1 < 32*sqsize c w j*‖dyn c k‖^2 ∧
    InjOn ((quad c)^[k]) (ball c (2048*sqsize c w j)) := by
  have x := W₀.tail_branch e (by omega : j < n) z₀ (by norm_num) (le_refl (32:ℝ)) a b g
  have y := x.gain (no_short_of_out s n)
  refine ⟨by linarith only [y],?_⟩
  rw [show (2048:ℝ)*sqsize c w j = 32*(2*32*sqsize c w j) by ring]
  exact x.univalent

end
end MandelbrotArea.Periods.Surgery.RootFloor
