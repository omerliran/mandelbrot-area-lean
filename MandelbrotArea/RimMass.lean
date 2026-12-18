module

public import MandelbrotArea.RimCost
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
# Elimination of the cutting weights in the disk and energy estimates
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

@[expose] public def discount (C τ σ : ℝ) :=
  min (1/2) (min (unit C τ σ) (tariff C τ σ))

@[expose] public def coefficient (α C τ σ : ℝ) :=
  discount C τ σ / factor C τ σ ^ rate α

@[expose] public def mass (c : ℂ) (i : ℕ) (κ β : ℝ) := κ * ‖dyn c (i+1)‖ ^ β

public lemma Saving.discount_pos (ds : Saving α C) (qt : 0 < τ) (us : Short σ τ) :
    0 < discount C τ σ := by
  have := ds.unit_pos qt us
  have := ds.tariff_pos qt us
  unfold discount
  positivity

public lemma Saving.coefficient_pos (ds : Saving α C) (qt : 0 < τ) (us : Short σ τ) :
    0 < coefficient α C τ σ :=
  div_pos (ds.discount_pos qt us) (Real.rpow_pos_of_pos (ds.factor_pos qt us) _)

public lemma mass_pos (s : InfiniteReturns c) (a : 0 < κ) (β : ℝ) (i : ℕ) :
    0 < mass c i κ β := by
  have t : 0 < ‖dyn c (i+1)‖ := norm_pos_iff.mpr (dyn_before_return fun j _ ↦ s.no_center j)
  exact mul_pos a (Real.rpow_pos_of_pos t _)

variable {w : ℝ}

public lemma Controlled.weighted (h : Controlled c i f g v R τ σ α C w)
    (ds : Saving α C) (qt : 0 < τ) (us : Short σ τ) :
    mass c i (coefficient α C τ σ) (rate α) ≤ discount C τ σ * w := by
  have y := ds.unit_pos qt us
  have b := h.direct ds qt us
  rw [constant,div_mul_eq_mul_div] at b
  rw [mass,coefficient,div_mul_eq_mul_div]
  apply le_of_mul_le_mul_left _ y
  apply le_trans _ (show _ ≤ unit C τ σ * (discount C τ σ * w) from
    (mul_le_mul_of_nonneg_left b (ds.discount_pos qt us).le).trans_eq (by ring))
  exact le_of_eq (by ring)

public lemma Controlled.three (h : Controlled c i f g v R τ σ α C w)
    (ds : Saving α C) (qt : 0 < τ) (us : Short σ τ) :
    let M₀ := mass c i (coefficient α C τ σ) (rate α)
    M₀ ≤ 1 ∧ M₀ ≤ unit C τ σ * w ∧ M₀^4 ≤ tariff C τ σ * w^4 := by
  have t := h.weighted ds qt us
  have b : discount C τ σ ≤ 1/2 := min_le_left _ _
  have z : discount C τ σ ≤ min (unit C τ σ) (tariff C τ σ) := min_le_right _ _
  have a := ds.discount_pos qt us
  have y := ds.coefficient_pos qt us
  refine ⟨t.trans ((mul_le_mul b h.small h.pos.le (by norm_num)).trans (by norm_num)),
    t.trans (mul_le_mul_of_nonneg_right (z.trans (min_le_left _ _)) h.pos.le),?_⟩
  apply le_trans (pow_le_pow_left₀ (by unfold mass; positivity) t 4)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_of_le_one a.le (by linarith) (by decide : (4:ℕ) ≠ 0)).trans
      (z.trans (min_le_right _ _))) (by positivity)

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
