module

public import MandelbrotArea.RimPrefixes
public import MandelbrotArea.TwinReturns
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
# Measuring the protected disk by the actual derivative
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

@[expose] public def rate (α : ℝ) := (1-α/2)⁻¹
@[expose] public def factor (C τ σ : ℝ) := 2048 * limit C / ((σ/2)*τ)
@[expose] public def constant (α C τ σ : ℝ) := unit C τ σ / factor C τ σ ^ rate α

public lemma Saving.rate_pos (d : Saving α C) : 0 < rate α :=
  inv_pos.mpr (by linarith only [d.lt])

public lemma Saving.factor_pos (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    0 < factor C τ σ := by
  have := u.1
  have : 0 < limit C := by linarith only [d.limit_large]
  unfold factor
  positivity

public lemma Saving.constant_pos (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    0 < constant α C τ σ :=
  div_pos (d.unit_pos q u) (Real.rpow_pos_of_pos (d.factor_pos q u) _)

variable {w : ℝ}

public lemma Controlled.output (h : Controlled c i f g v R τ σ α C w)
    (q : 0 < τ) (u : Short σ τ) :
    ‖dyn c (i+1)‖ ≤ factor C τ σ * w ^ (1-α/2) := by
  have := u.1
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [h.cost,mul_le_mul_of_nonneg_right h.toVisit.near.le
    (show 0 ≤ σ*τ*‖dyn c i‖ by positivity)]

public lemma Controlled.direct (h : Controlled c i f g v R τ σ α C w)
    (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    constant α C τ σ * ‖dyn c (i+1)‖ ^ rate α ≤ unit C τ σ * w := by
  have b := d.factor_pos q u
  have t := Real.rpow_le_rpow (norm_nonneg _) (h.output q u) d.rate_pos.le
  rw [Real.mul_rpow b.le (Real.rpow_nonneg h.pos.le _),← Real.rpow_mul h.pos.le,
    show (1-α/2) * rate α = 1 from mul_inv_cancel₀ (by linarith only [d.lt]),
    Real.rpow_one] at t
  rw [constant,div_mul_eq_mul_div,div_le_iff₀ (Real.rpow_pos_of_pos b _)]
  linarith only [mul_le_mul_of_nonneg_left t (d.unit_pos q u).le]

public lemma ClearDisk.shrink (b : ClearDisk c n r) (p : 0 < R) (l : R ≤ r) :
    ClearDisk c n R :=
  ⟨p,b.inj.mono (ball_subset_ball l),fun j k y m ↦ b.avoids j k y (ball_subset_ball l m)⟩

public lemma Buffered.direct_disk (h : Buffered c i f g v R τ σ α C w)
    (s : InfiniteReturns c) (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    ClearDisk c i (constant α C τ σ * ‖dyn c (i+1)‖ ^ rate α * ‖critical i c‖^2) := by
  have p := d.constant_pos q u
  have a := norm_pos_iff.mpr (s.no_center i)
  have b : 0 < ‖dyn c (i+1)‖ := norm_pos_iff.mpr (dyn_before_return fun j _ ↦ s.no_center j)
  exact (h.clearDisk s d q u).shrink (by positivity)
    (mul_le_mul_of_nonneg_right (h.direct d q u) (sq_nonneg _))

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
