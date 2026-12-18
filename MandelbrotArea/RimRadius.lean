module

public import MandelbrotArea.RimSaving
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
# A disk about the actual critical value on the selected sheet

The conformal radius is bounded below by a constant times the weight
times the square of the target scale.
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


variable {w : ℝ}

@[expose] public def fraction (C τ σ : ℝ) := σ*τ/(256*limit C)

public lemma Saving.fraction_pos (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    0 < fraction C τ σ := by
  have e := u.1
  have p : 0 < limit C := by linarith only [d.limit_large]
  unfold fraction
  positivity

public lemma Buffered.radius (h : Buffered c i f g v R τ σ α C w)
    (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    fraction C τ σ * w * R^2 ≤ (1-‖v‖)*‖deriv g v‖ := by
  have b := h.toVisit
  have p := b.source_pos
  have y := h.pos
  have x := u.1
  have a := sub_pos.mpr b.rim
  have l : 0 < limit C := by linarith only [d.limit_large]
  rw [fraction,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rcases h.source with j|j
  · have t := (Univalent.reverse_growth b.chart.source.ana b.chart.source.inj b.rim).2
    have g₀ : w*(τ*R^2) ≤ 128*((1-‖v‖)*‖deriv g v‖) := by
      linarith only [h.depth_lower,t,
        mul_le_mul_of_nonneg_right j.le b.origin_pos.le,mul_le_mul_of_nonneg_right j.le p.le]
    have z := mul_le_mul_of_nonneg_right u.2.1
      (show 0 ≤ w * (τ*R^2) by positivity)
    have m := mul_le_mul_of_nonneg_left d.limit_large
      (show 0 ≤ (1-‖v‖)*‖deriv g v‖ by positivity)
    linarith only [g₀,z,m,mul_pos a p]
  have t : w * (64*‖deriv g v‖) = σ*τ*R^2*(1-‖v‖) := by
    rw [j,massUnit,weight]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ y
  have h' := mul_le_mul_of_nonneg_right (h.margin d) (show 0 ≤ σ*τ*R^2 by positivity)
  linarith only [h',congrArg (fun z : ℝ ↦ 4*limit C*(1-‖v‖)*z) t]

public lemma Visit.size (h : Visit c R τ i f g v) :
    ‖critical i c‖ ≤ 1024*R*‖v‖ := by
  have b : MapsTo f disk (closedBall (f 0) (1024*R)) := by
    rw [h.chart.base]
    exact h.chart.bound.mono_right ball_subset_closedBall
  have w := Complex.dist_le_div_mul_dist_of_mapsTo_ball h.chart.target.ana.differentiableOn
    b h.inside
  rw [h.chart.base,dist_zero_right,dist_zero_right,div_one] at w
  rwa [h.chart.critical_value h.inside h.here]

public lemma Visit.relative (h : Visit c R τ i f g v) :
    ‖critical i c‖^2 ≤ 1048576 * R^2 * ‖v‖ := by
  have t := pow_le_pow_left₀ (norm_nonneg _) h.size 2
  linarith only [t,mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (norm_nonneg v) h.rim.le (by decide : (2:ℕ) ≠ 0)) (sq_nonneg R)]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
