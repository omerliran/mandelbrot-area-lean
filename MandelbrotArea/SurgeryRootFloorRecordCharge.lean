module

public import MandelbrotArea.SurgeryRootFloorRecordInterval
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
# An absolute lower bound over the entire interval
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

/-- A fixed cumulative drop after a weighted record requires
an absolute amount of derivative, however many steps are used. -/
public theorem record_charge (k : 1 ≤ K) (p : 0 < η) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c y : ℂ} {m n : ℕ}, c ∉ attracting →
      WeightedLow c K (m+1) → y ∈ zeros c n →
      (∀ i < m, ∀ x, (quad c)^[i] x = 0 → (1+η)*dist y c ≤ dist x c) →
      1 ≤ B*(∑ i ∈ Finset.Ico m (n+1), ‖dyn c (i+1)‖) := by
  obtain ⟨B,b,H⟩ := record_interval k p
  refine ⟨B*scaleCost,one_le_mul_of_one_le_of_one_le b scale_one,?_⟩
  intro c y m n s h Y G
  have f := zeros_finite c n
  obtain ⟨z,Z,U₀⟩ := f.toFinset.exists_min_image (fun z ↦ dist z c)
    ⟨y,f.mem_toFinset.mpr Y⟩
  have U (x) (X : x ∈ zeros c n) : dist z c ≤ dist x c := U₀ x (f.mem_toFinset.mpr X)
  obtain ⟨j,l,F⟩ := f.mem_toFinset.mp Z
  have o : 0 < dist z c := dist_pos.mpr fun a ↦ by
    rw [a,← critical_eq] at F
    exact LocalSize.no_zero s j F
  have W (i) (I : i < m) (x) (X : (quad c)^[i] x = 0) :
      (1+η)*dist z c ≤ dist x c :=
    (mul_le_mul_of_nonneg_left (U _ Y) (by positivity)).trans (G i I x X)
  have J : m ≤ j := le_of_not_gt fun e ↦
    (lt_mul_of_one_lt_left o (by linarith only [p] : 1 < 1+η)).not_ge (W j e _ F)
  have L₀ := H s h J F (fun _ ⟨i,I,X⟩ ↦ U _ ⟨_,I.trans (J.trans l),X⟩) W
  have R₀ := relative_expansion (m:=m) (n:=j) s
    (fun _ ⟨i,I,X⟩ ↦ U _ ⟨_,I.trans l,X⟩)
  have S₀ := Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.Ico m (j+1) ⊆ Finset.Ico m (n+1) by
      intro i v
      rw [Finset.mem_Ico] at v ⊢
      omega) (f:=fun i ↦ ‖dyn c (i+1)‖) (fun _ _ _ ↦ norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left S₀
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le b scale_one)))
  linarith only [L₀,mul_le_mul_of_nonneg_left R₀ (zero_le_one.trans b)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
