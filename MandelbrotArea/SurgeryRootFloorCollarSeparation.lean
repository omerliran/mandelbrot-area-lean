module

public import MandelbrotArea.SurgeryRootFloorCollarPeak
public import MandelbrotArea.SurgeryRootFloorCollarSpeed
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
# Uniform spacing in a disk with an earlier-root gap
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

/-- Separation in the entire smaller disk under two bounds on
the terminal derivative. Neither bound involves earlier derivatives. -/
public theorem collar_separation (t : LastDisk.width ≤ T) (p : 0 < η) (k : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c y z : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → Collar c n T η r →
      r*‖dyn c n‖ ≤ K → ‖dyn c (n+1)‖ ≤ K →
      (quad c)^[n] y = 0 → (quad c)^[n] z = 0 →
      dist y c ≤ (T+2*η)*r^2 → z ≠ y → δ*r^2 ≤ dist z y := by
  obtain ⟨A,a,H⟩ := LastDisk.exclude
  have a₀ : 1 ≤ A := by linarith only [a]
  have t₀ := one_le_mul_of_one_le_of_one_le a₀ k
  obtain ⟨C,b,G⟩ := collar_speed t p (A*K)
  obtain ⟨M,m₀,a₁,a₂,a₃⟩ := collar_window (2*(T+3*η)/η)
  have v := one_pos.trans_le b
  have o := one_pos.trans_le (rootCost_one m₀)
  let δ := (η/(8*C))/rootCost M
  refine ⟨δ,by unfold δ;positivity,?_⟩
  intro c y z n r s h D U F Z E e
  by_contra! f
  have q := sq_pos_of_pos h.pos
  have I : rootCost M*dist z y < η*r^2/(8*C) := by
    rw [← lt_div_iff₀' o]
    apply f.trans_le
    unfold δ
    exact le_of_eq (by ring)
  have J : η*r^2/(8*C) ≤ η*r^2 := div_le_self (by positivity) (by linarith only [b])
  have V (i) (l : i < n) (w) (m : w ∈ ball y (η*r^2/(8*C))) : (quad c)^[i] w ≠ 0 :=
    h.strict l (by linarith only [dist_triangle w y c,mem_ball.mp m,J,E,mul_pos p q])
  obtain ⟨w,l,W,v',L₀,B₀,B⟩ := PeakTube.centered F Z e V m₀ I
  obtain ⟨j,m,g⟩ := B₀.peak
  have X : dist w c ≤ (T+3*η)*r^2 := by
    linarith only [dist_triangle w y c,mem_ball.mp l,J,E]
  have Y : C < r^2*Rescaling.speed c j w := by
    have d := B j m g
    have f₀ : 0 ≤ Rescaling.speed c j w := norm_nonneg _
    rw [show 8*(η*r^2/(8*C))*Rescaling.speed c j w = (η*(r^2*Rescaling.speed c j w))/C by
      field_simp,one_lt_div v] at d
    exact d.trans_le (mul_le_of_le_one_left (by positivity) h.small)
  obtain ⟨k₀,d⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n from m)
  apply H s (collar_failure s h a t₀ W X B₀ a₁ a₂ a₃ d.symm g (G s h m X Y) _ _)
  · rw [(state c c n).2.deriv,mul_assoc]
    exact mul_le_mul_of_nonneg_left D (zero_le_one.trans a₀)
  rw [(state c c n).2.deriv,← critical_eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans a₀)
  change ‖critical n c‖*‖dyn c n‖ ≤ K
  rw [critical_step] at U
  linarith only [U,k]

end
end MandelbrotArea.Periods.Surgery.RootFloor
