module

public import MandelbrotArea.PhaseProduct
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
# A joint estimate for a critical return and a preimage of zero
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

/-- The auxiliary w measures how much distortion can be afforded at this return. -/
public structure Controlled (c : ℂ) (i : ℕ) (f g : ℂ → ℂ) (v : ℂ)
    (R τ σ α C w : ℝ) : Prop extends Visit c R τ i f g v where
  pos : 0 < w
  small : w ≤ 2
  cost : (σ/2)*(τ*R*‖dyn c i‖) ≤ limit C * w ^ (1-α/2)
  product : w^2 * (τ * phaseValue c i (g 0)) ≤ 8388608
  depth_lower : w*(τ*R^2) ≤ 4*‖deriv g 0‖
  relative : w*dist (g 0) c ≤ 2*‖deriv g 0‖
  depth_upper : w*‖deriv g 0‖ ≤ 134217728*R^2

public lemma Visit.center_control (h : Visit c R τ i f g v) (d : Saving α C)
    (s : InfiniteReturns c) (p : 0 < R) (q : 0 < τ) (u : Short σ τ) (l : ‖v‖ < 1/2) :
    Controlled c i f g v R τ σ α C 1 := by
  obtain ⟨k,b,y⟩ := h.central p q l
  refine ⟨h,one_pos,by norm_num,?_,by simpa using h.central_phase p q l,
    by linarith [h.origin_pos],by simpa,?_⟩
  · rw [Real.one_rpow,limit]
    linarith [d.pos,u.2.1,mul_le_mul_of_nonneg_left y u.1.le]
  have m := h.chart.no_sink s p h.here
  have t := (Univalent.reverse_growth h.chart.source.ana h.chart.source.inj h.rim).2
  linarith [mul_le_mul_of_nonneg_right l.le h.origin_pos.le,
    mul_le_mul_of_nonneg_right l.le h.source_pos.le]

public lemma Visit.rim_control (h : Visit c R τ i f g v) (s : InfiniteReturns c)
    (p : 0 < R) (q : 0 < τ) (b : τ ≤ 1/8) (u : Short σ τ) (l : 1/2 ≤ ‖v‖)
    (m : ¬ Costly c g v i R τ σ α C) :
    Controlled c i f g v R τ σ α C (massUnit g v R τ σ) := by
  have k := h.far l
  have t := (h.mark p q l).origin k (h.loads s p q l u)
  change massUnit g v R τ σ * _ ≤ _ at t
  obtain ⟨a,w⟩ := h.rim_product p q u
  have e := (h.entry s p q l u).pos
  have y : 0 < dist (g 0) c := by linarith [show 0 < τ*R^2 by positivity]
  have j : massUnit g v R τ σ * dist (g 0) c ≤ 2*‖deriv g 0‖ := by
    apply le_of_mul_le_mul_right _ y
    linarith only [t,mul_le_mul_of_nonneg_right k h.origin_pos.le]
  refine ⟨h,e,le_of_mul_le_mul_right (by linarith only [a,k]) y,(lt_of_not_ge m).le,
    h.rim_phase s p q l u,?_,j,?_⟩
  · linarith only [j,mul_le_mul_of_nonneg_left k e.le]
  linarith only [w,mul_le_mul_of_nonneg_right b (sq_nonneg R),sq_nonneg R]

public theorem joint (d : Saving α C) (h : InfiniteReturns c) (s : First c R τ n S)
    (q : τ ≤ 1/8) (u : Short σ τ) :
    ∃ i ≤ n, ∃ f g v w, Controlled c i f g v R τ σ α C w := by
  obtain ⟨i,t,f,g,v,k,e⟩ := encounter d h s q u
  rcases lt_or_ge ‖v‖ (1/2) with l|l
  · exact ⟨_,t,_,_,_,_,k.center_control d h s.pos s.rate u l⟩
  exact ⟨_,t,_,_,_,_,k.rim_control h s.pos s.rate q u l (e.resolve_left l.not_gt)⟩

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
