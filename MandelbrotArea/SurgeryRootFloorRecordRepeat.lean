module

public import MandelbrotArea.SurgeryRootFloorTimedClearance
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
# Early returns at radial minima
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


/-- A failed inverse at a radial record forces an arbitrarily close
early return in the plane with controlled time-weighted derivative. -/
public theorem record_repeat (m : ℕ) (p : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      (∀ i < n, ‖critical n c‖ ≤ ‖critical i c‖) →
      ¬ Backward.Inverse c (critical n c) c n (δ*‖critical n c‖) →
      ∃ i : ℕ, 2^m*i ≤ n ∧ timed c i ≤ 36^m*timed c n ∧
        dist (critical i c) (critical n c) < η*‖critical n c‖ := by
  obtain ⟨ε,u,v,Y⟩ := timed_clearance m p
  obtain ⟨δ,x,y,H⟩ := record_inverse (2^m) u v
  refine ⟨δ,x,y,?_⟩
  intro c n s h f
  by_contra! a
  have q : 0 < (2:ℕ)^m := by positivity
  have b : n+1 ≤ 2^m*(n/2^m+1) := Nat.lt_mul_div_succ n q
  have E := Y s b fun i l ↦ a i ((Nat.mul_le_mul_left _ (Nat.le_of_lt_succ l)).trans
    (Nat.mul_div_le ..))
  have l : n/2^m+1 ≤ n := by
    by_contra! z
    have g := E n z
    rw [dist_self] at g
    have r := mul_pos u (norm_pos_iff.mpr (LocalSize.no_zero s n))
    linarith only [r,g]
  exact f (H s b h l E)

end
end MandelbrotArea.Periods.Surgery.RootFloor
