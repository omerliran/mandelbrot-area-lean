module

public import MandelbrotArea.JointReturn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Trading phase distortion against expansion at a single return

Both factors are computed at the same iterate. The exponent comes from summing
the contributions of the univalent charts with a power strictly below two.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

@[expose] public def exponent (α : ℝ) := (1-α/2)/2

@[expose] public def jointBound (α C τ σ : ℝ) :=
  limit C * (4 + 8388608/τ) ^ exponent α / ((σ/2)*τ)

public lemma Saving.exponent_pos (d : Saving α C) : 0 < exponent α := by
  unfold exponent
  linarith [d.lt]

public lemma Saving.jointBound_pos (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    0 < jointBound α C τ σ := by
  have := d.pos
  have := u.1
  unfold jointBound limit
  positivity

public lemma phase_nonneg (c : ℂ) (i : ℕ) (x : ℂ) : 0 ≤ phaseValue c i x := by
  unfold phaseValue
  positivity

variable {w : ℝ}

namespace Controlled
variable (h : Controlled c i f g v R τ σ α C w)
include h

public lemma phase_weight (q : 0 < τ) :
    w^2 * (1+phaseValue c i (g 0)) ≤ 4 + 8388608/τ := by
  have t : w^2 * phaseValue c i (g 0) ≤ 8388608/τ := by
    rw [le_div_iff₀ q]
    linarith only [h.product]
  linarith [pow_le_pow_left₀ h.pos.le h.small 2]

public lemma mixed (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    R * ‖dyn c i‖ * (1+phaseValue c i (g 0)) ^ exponent α ≤ jointBound α C τ σ := by
  have e := phase_nonneg c i (g 0)
  have a := h.pos
  have b := u.1
  have t := Real.rpow_le_rpow (by positivity) (h.phase_weight q) d.exponent_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_two,← Real.rpow_mul a.le,
    show 2 * exponent α = 1-α/2 by unfold exponent; ring] at t
  rw [jointBound,le_div_iff₀ (by positivity)]
  have m : 0 ≤ limit C := by have := d.pos; unfold limit; positivity
  linarith only [mul_le_mul_of_nonneg_left t m,mul_le_mul_of_nonneg_right h.cost
    (show 0 ≤ (1+phaseValue c i (g 0)) ^ exponent α by positivity)]

public lemma before (d : Saving α C) (p : 0 < R) (q : 0 < τ) (u : Short σ τ) :
    R * ‖dyn c i‖ ≤ jointBound α C τ σ :=
  (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
    (le_add_of_nonneg_right (phase_nonneg c i (g 0))) d.exponent_pos.le)).trans (h.mixed d q u)

public lemma after (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    ‖dyn c (i+1)‖ * (1+phaseValue c i (g 0)) ^ exponent α ≤ 2048 * jointBound α C τ σ := by
  have e := phase_nonneg c i (g 0)
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [h.mixed d q u,mul_le_mul_of_nonneg_right h.toVisit.near.le
    (show 0 ≤ ‖dyn c i‖ * (1+phaseValue c i (g 0)) ^ exponent α by positivity)]

end Controlled

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
