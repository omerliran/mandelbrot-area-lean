module

public import MandelbrotArea.SurgeryRootFloorTimedLoss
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
# Halving time and controlling the same unsuccessful visit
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

/-- Pass to an earlier unsuccessful visit while retaining both
the reference point and a uniform time-weighted derivative bound. -/
public theorem controlled_half :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ {c y : ℂ} {n : ℕ},
        c ∉ attracting → 0 < ‖y‖ → (∀ i < n, ‖y‖ ≤ ‖critical i c‖) →
        Unprotected c y (γ*‖y‖) n →
        ∃ i : ℕ, 2*i ≤ n ∧ Unprotected c y (δ*‖y‖) i ∧ timed c i ≤ C*timed c n := by
  obtain ⟨C,b,H⟩ := timed_loss
  refine ⟨C,b,?_⟩
  intro δ p v
  obtain ⟨γ,a,u,Y⟩ := unprotected_earlier 1 (show 0 < δ/4 by positivity)
    (by linarith only [v])
  refine ⟨γ,a,by linarith only [u,p],?_⟩
  intro c y n s r h F
  obtain ⟨j,J,w⟩ := Y s r h F
  have n₀ := F.positive
  have d := F.1
  have g := mul_le_mul_of_nonneg_right u r.le
  have q := mul_le_mul_of_nonneg_right v r.le
  have L : δ/2*‖y‖ ≤ ‖critical n c‖ := by
    have y₁ := norm_le_norm_sub_add y (critical n c)
    rw [dist_comm,dist_eq_norm] at d
    linarith only [y₁,d,g,q,r]
  have U : ‖critical n c‖ ≤ 2*‖y‖ := by
    have y₁ := norm_le_norm_sub_add (critical n c) y
    rw [dist_eq_norm] at d
    linarith only [y₁,d,g,q,r]
  let t := n/2+1
  have X : ¬ Protected c (critical n c) t (δ/2*‖y‖) := by
    intro W
    apply w.2
    have A : j < t := by unfold t; norm_num at J; omega
    exact inverse_reduce (W j A (by linarith only [w.1,g,d,dist_triangle_right (critical j c) (critical n c) y])) (by positivity)
        (by linarith only [mul_pos p r])
  obtain ⟨i,e,q₀,B⟩ := H s (by positivity) L (fun i l ↦ by linarith only [U,h i l])
    (by unfold t; omega) (by unfold t; omega) X
  refine ⟨i,by unfold t at e; omega,⟨?_,?_⟩,B⟩
  · linarith only [d,q₀.1,g,mul_pos p r,dist_triangle (critical i c) (critical n c) y]
  intro I
  exact q₀.2 (inverse_reduce I (by positivity) (by linarith only [mul_pos p r]))

end
end MandelbrotArea.Periods.Surgery.RootFloor
