module

public import MandelbrotArea.RescaleFreeDrop
public import MandelbrotArea.ReciprocalChain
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
# Signed first moments and a reciprocal recurrence off the critical orbit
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

/-- Squared magnitudes are needed for an error estimate even at
a complex parameter. The main term retains the phases. -/
@[expose] public def energy (c : ℂ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, ‖weightAt c i‖^2

@[expose] public def slope (c : ℂ) (ξ : ℂ) : ℕ → ℂ
  | 0 => ξ
  | i+1 => (slope c ξ i)^2 / (slope c ξ i + weightAt c i)

public lemma energy_step (c : ℂ) (i : ℕ) :
    energy c (i+1) = energy c i + ‖weightAt c i‖^2 := Finset.sum_range_succ _ _

public lemma energy_nonneg (c : ℂ) (i : ℕ) : 0 ≤ energy c i :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public lemma energy_le (c : ℂ) (h : i ≤ j) : energy c i ≤ energy c j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ ↦ sq_nonneg _)

public lemma moment_step (c : ℂ) (i : ℕ) :
    signedMoment c 1 (i+1) = signedMoment c 1 i + weightAt c i := by
  simp only [signedMoment,Finset.sum_range_succ,pow_one]

public lemma next (p : ν+μ ≠ 0) :
    ν^2/(ν+μ) = ν-μ+μ^2/(ν+μ) := by field_simp;ring

public lemma shift (p : slope c ξ i + weightAt c i ≠ 0) :
    slope c ξ (i+1) - (ξ - signedMoment c 1 (i+1)) =
      slope c ξ i - (ξ - signedMoment c 1 i) +
        (weightAt c i)^2 / (slope c ξ i + weightAt c i) := by
  rw [slope,next p,moment_step]
  ring

public lemma quadratic (p : ν+μ ≠ 0) :
    (ν+2*μ) * (ν^2/(ν+μ))^2 =
      ν^3 * (1-(μ/(ν+μ))^2) := by field_simp;ring

/-- An exact finite identity at a shifted initial point. All required
denominators are in the antecedent, including any loss of a sheet. -/
public theorem displacement (s : c ∉ attracting) (r : ξ*z^2 = 1)
    (p : ∀ i < j, slope c ξ i + weightAt c i ≠ 0) :
    slope c ξ j * ((quad c)^[j+1] z - critical j c) = dyn c j := by
  induction j with
  | zero => simpa [slope,quad,critical,dyn,orbit] using r
  | succ j ih =>
    have y := ih (fun i l ↦ p i (by omega))
    have t := p j (Nat.lt_succ_self j)
    have w := LocalSize.no_zero s j
    rw [slope,dyn_succ,iterate_succ_apply' _ (j+1)]
    rw [div_mul_eq_mul_div,div_eq_iff t]
    rw [show critical (j+1) c = quad c (critical j c) from rfl,weightAt,← y]
    unfold quad
    field_simp
    ring

public theorem landing (s : c ∉ attracting) (r : ξ*z^2 = 1)
    (p : ∀ i < j, slope c ξ i + weightAt c i ≠ 0)
    (e : (quad c)^[j+1] z = 0) :
    slope c ξ j = -(2*weightAt c j) := by
  have t := displacement s r p
  have w := LocalSize.no_zero s j
  rw [e,zero_sub] at t
  rw [weightAt,← t]
  field_simp

end Signed

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
