module

public import MandelbrotArea.SurgeryRootFloorRecordSlope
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
# A spatial coverage criterion without cancellation assumptions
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


/-- A single spatial drop at a weighted derivative record
forces a component of the predicted exact period. Neither the
complex sum nor any parameter distance is an input. -/
public theorem record_component (k : 1 ≤ K) :
    ∃ T D : ℝ, 2 ≤ T ∧ 0 < D ∧ ∀ {c y : ℂ} {n : ℕ}, c ∉ attracting →
      0 < n → WeightedLow c K (n+1) → y ∈ zeros c n →
      (∀ z ∈ zeros c (n-1), T*dist y c ≤ dist z c) →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨B,b,F⟩ := record_drop k one_pos le_rfl
  have u := one_le_mul_of_one_le_of_one_le b scale_one
  obtain ⟨L,D,l,d,H⟩ := TerminalPacking.exact_period k
    (one_le_mul_of_one_le_of_one_le u k) (by norm_num : (0:ℝ) ≤ 2)
  let T := max 2 (scaleCost*L^2*(B*K))
  have t : 2 ≤ T := le_max_left ..
  have A : scaleCost*L^2*(B*K) ≤ T := le_max_right ..
  refine ⟨T,D,t,d,?_⟩
  intro c y n s j r Y G
  have q := one_pos.trans_le b
  obtain ⟨P,E⟩ := F s r Y (fun i h z e ↦
    (mul_le_mul_of_nonneg_right (by linarith only [t] : 1+1 ≤ T) dist_nonneg).trans
      (G z ⟨i,by omega,e⟩))
  have r₀ := r.bounded (no_short_of_out s _)
  have V := P.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left r₀ q.le) dist_nonneg)
  have h : Contacts.Deep c n L := by
    intro i I
    obtain ⟨z,⟨a,h,e⟩,W⟩ := first_root s i
    have Z := G z ⟨a,by omega,e⟩
    have u := one_pos.trans_le scale_one
    apply le_of_sq_le_sq _ (norm_nonneg _)
    apply le_of_mul_le_mul_left _ u
    rw [mul_pow]
    linarith only [W,Z,mul_le_mul_of_nonneg_right A (dist_nonneg (x:=y) (y:=c)),
      mul_le_mul_of_nonneg_left V (mul_nonneg u.le (sq_nonneg L))]
  exact H s j r₀ h (record_slope s r (Powers.weaker h (by linarith only [l]))
    (one_pos.trans_le u) E)

/-- Under failure, the nearest preimage distance can drop by at
most a bounded factor at every late weighted derivative record. -/
public theorem record_coverage (k : 1 ≤ K) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, WeightedLow c K (n+1) ∧ ∃ y ∈ zeros c n,
        ∀ z ∈ zeros c (n-1), T*dist y c ≤ dist z c) → Ample c := by
  obtain ⟨T,D,t,d,H⟩ := record_component k
  refine ⟨T,t,?_⟩
  intro c s h
  apply VariableDisk.repeated d
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨u,y,Y,G⟩,j⟩
  exact H s j u Y G

/-- In particular the same test works at ordinary derivative records. -/
public theorem low_drop_coverage (k : 1 ≤ K) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, Low c K (n+1) ∧ ∃ y ∈ zeros c n,
        ∀ z ∈ zeros c (n-1), T*dist y c ≤ dist z c) → Ample c := by
  obtain ⟨T,t,H⟩ := record_coverage k
  exact ⟨T,t,fun s h ↦ H s (h.mono fun _ e ↦ ⟨weighted_of_low e.1 k,e.2⟩)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
