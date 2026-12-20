module

public import MandelbrotArea.SurgeryRootFloorPrefixChoice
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
# An obstruction at the order of an individual contact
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

/-- When the orbit stays above the floor, a single contact of
small radius obstructs the branch through c at its own order. -/
public theorem contact_failure (s : c ∉ attracting) (r : 0 < ‖y‖)
    (h : ∀ i < j, ‖y‖ ≤ ‖critical i c‖) (v : δ ≤ 1)
    (w : dist (critical k c) y < δ*‖y‖)
    (u : d ≤ 1/(256*scaleCost)*(δ*‖y‖)) (G : Hit c j k d g z) :
    Unprotected c y (δ*‖y‖) k := by
  refine ⟨w,fun A ↦ ?_⟩
  let α := 1/(256*scaleCost)
  have P := zero_lt_one.trans_le Span.scale_one
  have a : 0 < α := by unfold α; positivity
  have L : 256*scaleCost*α = 1 := by unfold α; field_simp
  have b : α ≤ 1/2 := by
    linarith only [L,mul_le_mul_of_nonneg_right Span.scale_one a.le]
  have f := G.prior
  have e := mul_le_of_le_one_left r.le v
  have U : ‖critical k c‖ ≤ 2*‖y‖ := by
    rw [dist_eq_norm] at w
    linarith only [w,e,norm_le_norm_sub_add (critical k c) y]
  have Z := reflected_small (η:=α) s G A (e.trans (h k f)) u b
  have B := pow_le_pow_left₀ r.le (h (j-k-1) (by omega)) 2
  linarith only [Z,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) U 2)
    (mul_pos P a).le,congrArg (fun x : ℝ ↦ x*‖y‖^2) L,B,sq_nonneg ‖y‖]

end
end MandelbrotArea.Periods.Surgery.RootFloor
