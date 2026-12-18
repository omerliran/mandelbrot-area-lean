module

public import MandelbrotArea.WeightedDescent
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
# Bounds at both ends of the selected inverse branch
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

variable {W : ℝ}

namespace Visit
variable (h : Visit c R τ i f g v)
include h

public lemma first : ‖mulAt c (g 0) i‖ * ‖deriv g 0‖ ≤ 1024*R := by
  rw [h.chart.slope Charts.center_mem]
  exact origin_bound h.chart.target h.chart.bound h.chart.base

omit h in
public lemma phase :
    phaseValue c i (g 0) = ‖mulAt c (g 0) i‖^2 * dist (g 0) c := by
  rw [phaseValue,dist_comm,dist_eq_norm]
  rfl

public lemma central (p : 0 < R) (q : 0 < τ) (l : ‖v‖ < 1/2) :
    τ*R^2 ≤ 3*‖deriv g 0‖ ∧ dist (g 0) c ≤ 2*‖deriv g 0‖ ∧
      τ*R*‖dyn c i‖ ≤ 1048576 := by
  obtain ⟨z,t,e⟩ := h.wide
  have y := Univalent.growth h.chart.source.ana h.chart.source.inj h.rim
  have x : 1/4 ≤ (1-‖v‖)^2 := by nlinarith
  rw [h.here,← dist_eq_norm,dist_comm,le_div_iff₀ (by linarith : 0 < (1-‖v‖)^2)] at y
  have u : dist (g 0) c ≤ 2*‖deriv g 0‖ := by
    linarith [mul_le_mul_of_nonneg_right x (dist_nonneg (x:=g 0) (y:=c)),
      mul_le_mul_of_nonneg_left l.le (norm_nonneg (deriv g 0))]
  have b := short_growth h.chart.source.ana h.chart.source.inj t
  refine ⟨by linarith [dist_triangle (g z) (g 0) c,norm_nonneg (deriv g 0)],u,?_⟩
  exact le_of_not_gt fun d ↦ l.not_ge (h.chart.pay p q h.inside h.here t e d.le).1

public lemma central_phase (p : 0 < R) (q : 0 < τ) (l : ‖v‖ < 1/2) :
    τ*phaseValue c i (g 0) ≤ 8388608 := by
  obtain ⟨b,m,_⟩ := h.central p q l
  have w : τ*dist (g 0) c * R^2 ≤ 6*‖deriv g 0‖^2 := by
    linarith only [mul_le_mul b m dist_nonneg (by positivity)]
  rw [phase]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  linarith only [pow_le_pow_left₀ (by positivity) h.first 2,sq_pos_of_pos p,
    mul_le_mul_of_nonneg_right w (sq_nonneg ‖mulAt c (g 0) i‖)]

public lemma rim_product (p : 0 < R) (q : 0 < τ) (a : Short σ τ) :
    massUnit g v R τ σ * dist (g 0) c ≤ τ*R^2 ∧
      massUnit g v R τ σ * ‖deriv g 0‖ ≤ τ*R^2 := by
  have u := h.source_pos
  have r := Univalent.reverse_growth h.chart.source.ana h.chart.source.inj h.rim
  rw [h.here,← dist_eq_norm] at r
  have e := a.1
  have d := a.2.1
  constructor
  · unfold massUnit weight
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left r.1 e.le,
      mul_le_mul_of_nonneg_right d u.le,u]
  unfold massUnit weight
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left r.2 e.le,
    mul_le_mul_of_nonneg_right d u.le,u]

public lemma rim_phase (s : InfiniteReturns c) (p : 0 < R) (q : 0 < τ)
    (l : 1/2 ≤ ‖v‖) (a : Short σ τ) :
    massUnit g v R τ σ ^ 2 * (τ * phaseValue c i (g 0)) ≤ 8388608 := by
  have b := h.far l
  have r : 0 < dist (g 0) c := by linarith [show 0 < τ*R^2 by positivity]
  have k := (h.mark p q l).origin b (h.loads s p q l a)
  change massUnit g v R τ σ * _ ≤ _ at k
  have t := mul_le_mul_of_nonneg_right k (norm_nonneg (mulAt c (g 0) i))
  have j : massUnit g v R τ σ * (dist (g 0) c)^2 * ‖mulAt c (g 0) i‖ ≤
      1024 * R * (τ*R^2) := by
    linarith only [t,mul_le_mul_of_nonneg_left h.first (by positivity : 0 ≤ τ*R^2)]
  have y := (h.entry s p q l a).pos
  rw [phase]
  apply le_of_mul_le_mul_right _ (pow_pos r 3)
  linarith only [pow_le_pow_left₀ (by positivity) b 3,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) j 2) q.le]

end Visit

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
