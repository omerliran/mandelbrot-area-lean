module

public import MandelbrotArea.RimSpherical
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
# Square summability of the spherical derivatives of the forward orbit through the selected time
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

open Rigidity.Moving

public lemma Visit.spherical_sum (h : Visit c R τ i f g v) (b : 0 < B)
    (p : 0 < r) (l : r ≤ 1) (m : clearance c i (r * (2048 * R))) :
    ∑ j ∈ Finset.range i, (r * (1-‖v‖)^3 * ‖deriv g v‖ * density c B j)^2 ≤ 110976 := by
  have a := h.chart.string
  have d := smaller_string a p l
  have k : clearance c i (Moving.scale (dilate (images c g) r) i) := by
    rw [smaller_scale a p le_rfl]
    exact fun j w ↦ (mul_le_mul_of_nonneg_left h.chart.last p.le).trans (m j w)
  have t := d.spherical k (I:=Finset.range i) (fun _ w ↦ Finset.mem_range.mp w) b
  refine le_trans ?_ (show (4:ℝ) * _ ≤ 110976 from
    (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j w ↦ ?_
  have y := Finset.mem_range.mp w
  have u := sub_pos.mpr h.rim
  rw [smaller_scale a p y.le,dilate,comp_apply,mul_zero,show (4:ℝ) = 2^2 by norm_num,
    ← mul_pow]
  apply pow_le_pow_left₀ (by unfold density; positivity)
  rw [mul_assoc r, mul_assoc r, mul_assoc r, mul_div_assoc, mul_left_comm 2 r]
  exact mul_le_mul_of_nonneg_left (h.spherical y b) p.le

@[expose] public def shift (C τ σ : ℝ) :=
  min (1/2048) (Real.sqrt (unit C τ σ / 72) / 2048)

public lemma Saving.shift_pos (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    0 < shift C τ σ := by
  have := d.unit_pos q u
  unfold shift
  positivity

variable {w : ℝ}

public lemma Buffered.early (h : Buffered c i f g v R τ σ α C w)
    (s : InfiniteReturns c) (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    clearance c i (shift C τ σ * w * ‖critical i c‖ * 2048) := by
  intro j l
  have a := (h.clearDisk s d q u).size s l.le
  have b := d.unit_pos q u
  have z := d.shift_pos q u
  have y : (2048 * shift C τ σ)^2 ≤ unit C τ σ / 72 := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) (Real.sq_sqrt (by positivity)).le
    linarith only [show shift C τ σ ≤ Real.sqrt (unit C τ σ / 72) / 2048 from min_le_right _ _]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [a,mul_le_mul_of_nonneg_right y (sq_nonneg (w * ‖critical i c‖)),
    mul_le_mul_of_nonneg_right h.small (show 0 ≤ unit C τ σ * w * ‖critical i c‖^2
      by have := h.pos; positivity)]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
