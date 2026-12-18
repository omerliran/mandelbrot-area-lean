module

public import MandelbrotArea.RimEnergy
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
# Uniform energy at all radii for one and the same choice of time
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

@[expose] public def tariff (C τ σ : ℝ) := shift C τ σ * fraction C τ σ / (4096 * limit C)

public lemma Saving.tariff_pos (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    0 < tariff C τ σ := by
  have := d.shift_pos q u
  have := d.fraction_pos q u
  have : 0 < limit C := by linarith only [d.limit_large]
  unfold tariff
  positivity

variable {w : ℝ}

namespace Buffered

variable (h : Buffered c i f g v R τ σ α C w) (ds : Saving α C) (p : 0 < R)
    (qt : 0 < τ) (us : Short σ τ)
include h p

public lemma ratio : shift C τ σ * w * ‖critical i c‖ / R ≤ 1 := by
  have b : shift C τ σ ≤ 1/2048 := min_le_left _ _
  have t := mul_le_mul b h.small h.pos.le (by norm_num)
  rw [div_le_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_right t (norm_nonneg (critical i c)),h.toVisit.near]

include ds qt us

public lemma fee :
    tariff C τ σ * w^4 * ‖critical i c‖^2 ≤
      shift C τ σ * w * ‖critical i c‖ / R * (1-‖v‖)^3 * ‖deriv g v‖ := by
  have b := ds.shift_pos qt us
  have t := ds.fraction_pos qt us
  have m := h.pos
  have y : 0 < limit C := by linarith only [ds.limit_large]
  have a := sub_pos.mpr h.toVisit.rim
  have e := mul_le_mul (h.margin ds) (h.radius ds qt us) (by positivity) (by positivity)
  rw [tariff,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) p]
  linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ shift C τ σ * w * ‖critical i c‖ by positivity),
    mul_le_mul_of_nonneg_right h.toVisit.near.le
      (show 0 ≤ shift C τ σ * fraction C τ σ * w^4 * ‖critical i c‖ * R by positivity)]

public theorem energy (s : InfiniteReturns c) (b : 0 < B) :
    ∑ j ∈ Finset.range i, (tariff C τ σ * w^4 * ‖critical i c‖^2 * density c B j)^2 ≤
      110976 := by
  have a := norm_pos_iff.mpr (s.no_center i)
  have z := ds.shift_pos qt us
  have t := ds.tariff_pos qt us
  have m := h.pos
  apply le_trans _ (h.toVisit.spherical_sum b (by positivity) (h.ratio p) ?_)
  · refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by unfold density; positivity)
      (mul_le_mul_of_nonneg_right (h.fee ds p qt us) (by unfold density; positivity)) 2
  rw [show shift C τ σ * w * ‖critical i c‖ / R * (2048*R) =
    shift C τ σ * w * ‖critical i c‖ * 2048 by field_simp]
  exact h.early s ds qt us

end Buffered

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
