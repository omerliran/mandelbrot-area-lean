module

public import MandelbrotArea.SurgeryRootFloorTimedHit
public import MandelbrotArea.SurgeryRootFloorProtectedScore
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
# Forcing a controlled contact using only the initial radial floor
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

/-- With a radial floor only on the prefix, failure on a sufficiently
small disk forces a timed contact in a prescribed larger disk. No
hypothesis here is made on the derivative or on the middle visits. -/
public theorem force_pair (a : 0 < α) (j : α ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ α ∧ ∀ {c y : ℂ} {n t : ℕ},
      c ∉ attracting → 0 < ‖y‖ → (∀ i < t, ‖y‖ ≤ ‖critical i c‖) →
      dist (critical n c) y ≤ γ*‖y‖ →
      ¬ Backward.Inverse c (critical n c) c n (γ*‖y‖) →
      ∃ l k, (l,k) ∈ obstructionPairs c n (max t (n-t)) (α/2*‖y‖) ∧
        timed c k ≤ 516*timed c n := by
  obtain ⟨ε,e,G⟩ := radial_no_return (show 0 < α/8 by positivity)
    (by linarith only [j])
  obtain ⟨β,b,q,H⟩ := older_hit e
  have v := mul_le_of_le_one_left (show 0 ≤ α/8 by positivity) q
  refine ⟨β*(α/8),by positivity,by linarith only [v,a],?_⟩
  intro c y n t s r h d f
  rw [mul_assoc] at d f
  refine timed_hit s (by omega) ?_
  intro A
  have w := mul_le_of_le_one_left (show 0 ≤ α/8*‖y‖ by positivity) q
  have Y : CappedFree c y (max t (n-t)) n (2*(α/8*‖y‖)) :=
    CappedFree.move A (by linarith only [w,d,dist_nonneg (x:=critical n c) (y:=y)])
      (by linarith)
  have p : 0 < α/8*‖y‖ := by positivity
  obtain ⟨P,Z⟩ := Y.pull p
  exact Z (H s p P (G r h) d f)

end
end MandelbrotArea.Periods.Surgery.RootFloor
