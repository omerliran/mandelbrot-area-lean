module

public import MandelbrotArea.SurgeryRootFloorLevelAccess
public import MandelbrotArea.SurgeryRootFloorTimedPrefix
public import MandelbrotArea.SurgeryRootFloorDiskProtection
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
# Separation using time and the derivative
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}


/-- A separation test among early visits with small time-weighted
derivative suffices to protect a smaller disk against all early visits. -/
public theorem timed_clearance (m : ℕ) (p : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ 6*ε ≤ 1 ∧
      ∀ {c : ℂ} {n t : ℕ}, c ∉ attracting → n+1 ≤ 2^m*t →
      (∀ i < t, timed c i ≤ 36^m*timed c n →
          η*‖critical n c‖ ≤ dist (critical i c) (critical n c)) →
      ∀ i < t, 4*(ε*‖critical n c‖) ≤ dist (critical i c) (critical n c) := by
  let ε := min (1/6) (η/(4*2^m))
  have u : (0:ℝ) < 2^m := by positivity
  have v : 0 < ε := by unfold ε; positivity
  have l : ε ≤ η/(4*2^m) := min_le_right ..
  have k := (le_div_iff₀ (by positivity : (0:ℝ) < 4*2^m)).mp l
  refine ⟨ε,v,by linarith only [show ε ≤ 1/6 from min_le_left ..],?_⟩
  intro c n t s I a j y
  obtain ⟨i,e,_,d,b⟩ := timed_prefix m (no_short_of_out s n) I y
  apply le_of_mul_le_mul_left _ u
  linarith only [a i e b,d,mul_le_mul_of_nonneg_right k (norm_nonneg (critical n c)),
    dist_nonneg (x:=critical j c) (y:=critical n c)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
