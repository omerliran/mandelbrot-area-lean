module

public import MandelbrotArea.SplitDepth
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
A product estimate involving only the critical orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {f : ℂ → ℂ} {S : Set ℂ}

variable {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity


@[expose] public def imbalance (c : ℂ) (n j : ℕ) : ℝ :=
  1 + ‖critical j c‖^2 / ‖critical n c‖^2 +
    ‖dyn c (j+1)‖ / ‖dyn c (n+1)‖ + ‖dyn c (n+1)‖ / ‖dyn c (j+1)‖

public lemma imbalance_pos (c : ℂ) (n j : ℕ) : 0 < imbalance c n j := by
  unfold imbalance
  positivity

@[expose] public def splitBound (α C σ : ℝ) : ℝ :=
  2048 * (limit C * (2147483648:ℝ) ^ exponent α / ((σ/2)*(1/16)))

public lemma Saving.splitBound_pos (e : Saving α C) (u : Short σ (1/16)) :
    0 < splitBound α C σ := by
  have := e.pos
  have := u.1
  unfold splitBound limit
  positivity

variable {w : ℝ}
variable (a : Controlled c i f g v R (1/16) σ α C w)
    (s : InfiniteReturns c) (o : n = i+(j+1)) (d : R = 2*‖critical n c‖)
    (x₀ : (quad c)^[n-i] c ∈ g '' ball 0 (1/64))

namespace Controlled
include a s o d x₀

public lemma imbalance_weight :
    w^2 * imbalance c n j ≤ 2147483648 := by
  obtain ⟨p,q⟩ := a.ratio_weight s o d x₀
  have A := mul_le_mul_of_nonneg_left p a.pos.le
  have B := mul_le_mul_of_nonneg_left q a.pos.le
  rw [imbalance]
  linarith only [A,B,a.orbit_weight s o d x₀,a.small,pow_le_pow_left₀ a.pos.le a.small 2]

public lemma split_bound (e : Saving α C) (u : Short σ (1/16)) :
    ‖dyn c (i+1)‖ * imbalance c n j ^ exponent α ≤ splitBound α C σ := by
  have l := a.pos
  have b := u.1
  have t := imbalance_pos c n j
  have p := Real.rpow_le_rpow (by positivity) (a.imbalance_weight s o d x₀) e.exponent_pos.le
  rw [Real.mul_rpow (by positivity) t.le,← Real.rpow_two,← Real.rpow_mul l.le,
    show 2 * exponent α = 1-α/2 by unfold exponent; ring] at p
  have r : 0 ≤ limit C := by have := e.pos; unfold limit; positivity
  have z := Real.rpow_nonneg t.le (exponent α)
  have h : R * ‖dyn c i‖ * imbalance c n j ^ exponent α ≤
      limit C * (2147483648:ℝ) ^ exponent α / ((σ/2)*(1/16)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left p r,mul_le_mul_of_nonneg_right a.cost z]
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two,splitBound]
  linarith only [h,mul_le_mul_of_nonneg_right a.toVisit.near.le (mul_nonneg (norm_nonneg (dyn c i)) z)]

end Controlled

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
