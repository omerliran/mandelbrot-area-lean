module

public import MandelbrotArea.RescalePassageCircle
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
# From enclosing circles to linear projections after inversion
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

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
open Complex (exp)
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

variable {τ : ℝ}

public lemma line (i : 0 < τ) (j : τ ≤ u.re) (e : y ≠ c)
    (w : ‖u‖ * dist y c ≤ A*d) (a : A*d ≤ L*D*τ)
    (r : ∃ i ≤ n, critical i y = 0)
    (h : ∀ S : Set ℂ, IsCompact S → IsPreconnected S → c ∈ S →
      S ⊆ closedBall c (L*D) → (∀ z ∈ S, clear z D n) →
      ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0) :
    ∃ x z : ℂ, (∃ j < n, critical j z = 0) ∧ dist x z < D ∧
      (x ≠ c → (u*(y-c)/(x-c)).re = τ) := by
  let v := u*(y-c)/((2*τ : ℝ):ℂ)
  have U : u ≠ 0 := by intro D;rw [D,Complex.zero_re] at j;exact i.not_ge j
  have p : 0 < ‖v‖ := norm_pos_iff.mpr (div_ne_zero (mul_ne_zero U (sub_ne_zero.mpr e))
    (Complex.ofReal_ne_zero.mpr (by positivity)))
  have W : u*(y-c) = ((2*τ:ℝ):ℂ) * v := (mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (by positivity))).symm
  have E : 2*‖v‖ ≤ L*D := by
    rw [dist_eq_norm,← norm_mul,W,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at w
    apply le_of_mul_le_mul_left _ i
    linarith only [w,a]
  have M : dist y (c+v) ≤ ‖v‖ := by
    rw [dist_eq_norm,← sub_sub]
    apply le_of_mul_le_mul_left _ (show 0 < ‖((2*τ:ℝ):ℂ)‖ from
      norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (by positivity)))
    rw [← norm_mul,← norm_mul,mul_sub,← W,← sub_mul,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (PhaseHull.across i j) (norm_nonneg _)
  have O : dist c (c+v) = ‖v‖ := by simp [dist_eq_norm]
  obtain ⟨x,m,z,l,g⟩ := ring_hit p E O M r h
  refine ⟨x,z,l,g,fun x₀ ↦ ?_⟩
  rw [W,mul_div_assoc,Complex.re_ofReal_mul,
    PhaseHull.projection v x₀ ((mem_sphere.mp m).trans O.symm)]
  ring

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
