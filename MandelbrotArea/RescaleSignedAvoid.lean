module

public import MandelbrotArea.RescaleSignedChain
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
# A bound in the reciprocal plane using signed first moments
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

/-- The first moment with a single correction for a possible fold
at the next step. -/
@[expose] public def foldSite (c : ℂ) (i : ℕ) : ℂ :=
  signedMoment c 1 i - weightAt c i

/-- The first moment with the correction for hitting zero at that step. -/
@[expose] public def zeroSite (c : ℂ) (j : ℕ) : ℂ :=
  signedMoment c 1 j - 2*weightAt c j

public structure Avoid (c ξ : ℂ) (j : ℕ) (d : ℝ) : Prop where
  pos : 0 < d
  small : 4 * energy c j ≤ d^2
  far : ∀ i < j, d ≤ ‖ξ-foldSite c i‖

namespace Avoid
variable (avoid : Avoid c ξ j d)
include avoid

public lemma prior (h : i ≤ j) : Avoid c ξ i d :=
  ⟨avoid.pos,(mul_le_mul_of_nonneg_left (energy_le c h) (by norm_num : (0:ℝ) ≤ 4)).trans avoid.small,
    fun _ e ↦ avoid.far _ (e.trans_le h)⟩

public lemma half (h : i < j) (e :
    d*‖slope c ξ i - (ξ-signedMoment c 1 i)‖ ≤ 2 * energy c i) :
    d/2 ≤ ‖slope c ξ i + weightAt c i‖ := by
  have q : ‖slope c ξ i - (ξ-signedMoment c 1 i)‖ ≤ d/2 := by
    apply le_of_mul_le_mul_left _ avoid.pos
    linarith only [e,(avoid.prior h.le).small]
  have y : ξ-foldSite c i = (slope c ξ i + weightAt c i) -
      (slope c ξ i - (ξ-signedMoment c 1 i)) := by unfold foldSite;ring
  have w := avoid.far i h
  rw [y] at w
  linarith only [q,w.trans (norm_sub_le _ _)]

public theorem estimate :
    d*‖slope c ξ j - (ξ-signedMoment c 1 j)‖ ≤ 2 * energy c j := by
  induction j with
  | zero => simp [slope,signedMoment,energy]
  | succ j ih =>
    have u := ih (avoid.prior (Nat.le_succ j))
    have v := avoid.half (Nat.lt_succ_self j) u
    have b := (half_pos avoid.pos).trans_le v
    rw [shift (norm_pos_iff.mp b),energy_step]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) avoid.pos.le).trans ?_
    rw [norm_div,norm_pow,mul_add,mul_add]
    apply add_le_add u
    rw [← mul_div_assoc,div_le_iff₀ b]
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg ‖weightAt c j‖)]

public lemma separated (h : i < j) : d/2 ≤ ‖slope c ξ i + weightAt c i‖ :=
  avoid.half h (avoid.prior h.le).estimate

public lemma ne (i : ℕ) (h : i < j) : slope c ξ i + weightAt c i ≠ 0 :=
  norm_pos_iff.mp ((half_pos avoid.pos).trans_le (avoid.separated h))

public theorem at_zero (s : c ∉ attracting) (r : ξ*z^2 = 1)
    (e : (quad c)^[j+1] z = 0) :
    d*‖ξ-zeroSite c j‖ ≤ 2*energy c j := by
  have Q := avoid.estimate
  rw [landing s r avoid.ne e,← norm_neg] at Q
  have V : -(-(2*weightAt c j) - (ξ-signedMoment c 1 j)) = ξ-zeroSite c j := by
    unfold zeroSite;ring
  rwa [V] at Q

end Avoid

end Signed

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
