module

public import MandelbrotArea.RescaleSignedAvoid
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

/-!
# The exact change in the derivative after shifting the initial point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

open ReturnJet.Reciprocal
namespace Signed
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {ξ ν μ : ℂ} {C : ℝ}

@[expose] public def correction (c ξ : ℂ) (i : ℕ) :=
  (weightAt c i/(slope c ξ i + weightAt c i))^2

@[expose] public def slopeProduct (c ξ : ℂ) (j : ℕ) : ℂ :=
  ∏ i ∈ Finset.range j, (1 - correction c ξ i)

public lemma slopeProduct_step (c ξ : ℂ) (i : ℕ) :
    slopeProduct c ξ (i+1) = slopeProduct c ξ i * (1-correction c ξ i) :=
  Finset.prod_range_succ _ _

public lemma factor_step (p : ν+μ ≠ 0) (e : ν*x = (ν+2*μ)*y) :
    x*(ν^2/(ν+μ))^2 = y*ν^2*(1-(μ/(ν+μ))^2) := by
  field_simp
  linear_combination ν^3 * e

public lemma factor_next (s : c ∉ attracting) (r : ξ*z^2 = 1)
    (p : ∀ i < j+1, slope c ξ i + weightAt c i ≠ 0) :
    point c z (j+1) * (slope c ξ (j+1))^2 =
      critical j c * (slope c ξ j)^2 * (1-correction c ξ j) := by
  rw [slope,correction]
  apply factor_step (p _ (Nat.lt_succ_self j))
  have Y := displacement s r (j:=j) (fun i h ↦ p i (by omega))
  have H := LocalSize.no_zero s j
  rw [point,weightAt,← Y]
  field_simp
  ring

/-- Quadratic distortion leaves the product of terms of second order,
even when the sum of magnitudes of first-order terms is large. -/
public theorem factor_exact (s : c ∉ attracting) (r : ξ*z^2 = 1)
    (p : ∀ i < j, slope c ξ i + weightAt c i ≠ 0) :
    mulAt c z (j+1) * (slope c ξ j)^2 =
      2*z*ξ^2 * dyn c j * slopeProduct c ξ j := by
  induction j with
  | zero => simp [mulAt,dyn,orbit,slopeProduct,slope]
  | succ j ih =>
    have v := ih (fun i h ↦ p i (by omega))
    rw [mulAt_step c z (j+1),dyn_succ,slopeProduct_step]
    calc
      _ = 2*mulAt c z (j+1)*(point c z (j+1)*(slope c ξ (j+1))^2) := by ring
      _ = 2*critical j c*(mulAt c z (j+1)*(slope c ξ j)^2)*(1-correction c ξ j) := by
        rw [factor_next s r p]
        ring
      _ = _ := by rw [v];ring

end Signed

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
