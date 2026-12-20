module

public import MandelbrotArea.SurgeryRootFloorFewFailures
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
# Excluding early contacts uniformly at every protected scale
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

/-- A uniform fraction of an arbitrary protected scale. This works
even when the target is twice the minimum modulus. -/
public theorem relative_free :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/2 ∧ ∀ {c y : ℂ} {t n : ℕ} {R : ℝ},
      c ∉ attracting → 0 < R → 2*R ≤ ‖y‖ → (∀ i < n, ‖y‖ ≤ 2*‖critical i c‖) →
      Protected c y t R → ContactFree c y t n (α*R) := by
  have P := zero_lt_one.trans_le Span.scale_one
  let α := 1/(256*scaleCost)
  have u : 0 < α := by unfold α; positivity
  have a : 256*scaleCost*α = 1 := by unfold α; field_simp
  have b : α ≤ 1/2 := by
    linarith only [a,mul_le_mul_of_nonneg_right Span.scale_one u.le]
  refine ⟨α,u,b,?_⟩
  intro c y t n R s p v h M j k d g z l w r D F
  have m := F.prior
  have H : dist (critical k c) y < R := by
    linarith only [w,D,F.interior,dist_triangle (critical k c) (critical j c) y,
      mul_le_mul_of_nonneg_right b p.le]
  have Y : R ≤ ‖critical k c‖ := by linarith only [v,h k (by omega)]
  have U : ‖critical k c‖ ≤ 2*‖y‖ := by
    rw [dist_eq_norm] at H
    linarith only [H,v,p,norm_le_norm_sub_add (critical k c) y]
  have Z := reflected_small s F (M k r H) Y D b
  have B := pow_le_pow_left₀ (norm_nonneg _) (h (j-k-1) (by omega)) 2
  linarith only [Z,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) U 2)
    (mul_pos P u).le,congrArg (fun x : ℝ ↦ x*‖y‖^2) a,B]

end
end MandelbrotArea.Periods.Surgery.RootFloor
