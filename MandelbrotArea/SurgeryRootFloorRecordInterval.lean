module

public import MandelbrotArea.SurgeryRootFloorWindowExpansion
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
# Relative expansion over an arbitrary interval from a record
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

variable {l q p : ℕ}

/-- The depth m starts the interval. The derivative comparison
is required there only. The size of the interval is arbitrary. -/
public theorem record_interval (k : 1 ≤ K) (p : 0 < η) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c z : ℂ} {m n : ℕ}, c ∉ attracting →
      WeightedLow c K (m+1) → m ≤ n → (quad c)^[n] z = 0 →
      (∀ x ∈ zeros c m, dist z c ≤ dist x c) →
      (∀ i < m, ∀ x, (quad c)^[i] x = 0 → (1+η)*dist z c ≤ dist x c) →
      1 ≤ B*dist z c*expansion c m (n+1) := by
  let δ := min η 1
  have u : 0 < δ := lt_min p one_pos
  obtain ⟨B,b,H⟩ := record_disk k le_rfl u (min_le_right _ _)
  refine ⟨B,b,?_⟩
  intro c z m n s w l Z F G
  have o : 0 < dist z c := dist_pos.mpr fun a ↦ by
    rw [a,← critical_eq] at Z
    exact LocalSize.no_zero s n Z
  have J := (H s w o F (fun i I x X ↦ (mul_le_mul_of_nonneg_right
    (add_le_add_right (min_le_left _ _) 1) o.le).trans (G i I x X))
    z (by rw [mem_closedBall,one_mul])).1
  rw [Growth.deviation,← dist_eq_norm,← mul_assoc] at J
  have v := one_pos.trans_le b
  exact cost_to_root s l Z (by positivity) J

public theorem relative_expansion (s : c ∉ attracting)
    (u : ∀ x ∈ zeros c n, d ≤ dist x c) :
    2*d*expansion c m (n+1) ≤
      scaleCost*(∑ i ∈ Finset.Ico m (n+1), ‖dyn c (i+1)‖) := by
  rw [expansion,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i l
  obtain ⟨y,⟨j,v,Y⟩,e⟩ := first_root s i
  have I := (Finset.mem_Ico.mp l).2
  have G := (u _ ⟨j,by omega,Y⟩).trans e
  rw [← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr (LocalSize.no_zero s i)),critical_step]
  linarith only [mul_le_mul_of_nonneg_right G (norm_nonneg (dyn c i))]

end
end MandelbrotArea.Periods.Surgery.RootFloor
