module

public import MandelbrotArea.MixedReturn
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
# A return with control of the distance to the edge of the chart

One can charge a cut to the sheet alone when its mark is too close to
the boundary of the unit disk. The first unaffordable cut gives the
additional inequality recorded below.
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

public structure Buffered (c : ℂ) (i : ℕ) (f g : ℂ → ℂ) (v : ℂ)
    (R τ σ α C w : ℝ) : Prop extends Controlled c i f g v R τ σ α C w where
  reserve : w^α ≤ limit C * (1-‖v‖)^2
  source : ‖v‖ < 1/2 ∨ w = massUnit g v R τ σ

public lemma Saving.limit_large (d : Saving α C) : 4 ≤ limit C := by
  unfold limit
  linarith only [d.pos]

public lemma buffered (d : Saving α C) (h : InfiniteReturns c)
    (s : First c R τ n S) (q : τ ≤ 1/8) (u : Short σ τ) :
    ∃ i ≤ n, ∃ f g v w, trace c S n i ⊆ g '' disk ∧ Buffered c i f g v R τ σ α C w := by
  obtain ⟨i,l,f,g,v,m,k,e⟩ := follow_rim d h s.pos s.rate u s.wide.1 s.wide.2.1
    s.wide.2.2.1 (fun _ l _ _ _ ↦ visit s q l)
  rcases lt_or_ge ‖v‖ (1/2) with a|a
  · refine ⟨i,l,f,g,v,1,m,k.center_control d h s.pos s.rate u a,?_,.inl a⟩
    rw [Real.one_rpow]
    have t := mul_le_mul_of_nonneg_right d.limit_large (sq_nonneg (1-‖v‖))
    nlinarith only [a,t,sq_nonneg (‖v‖-1/2)]
  have y := e.resolve_left a.not_gt
  exact ⟨i,l,f,g,v,_,m,k.rim_control h s.pos s.rate q u a y.1,y.2.le,.inr rfl⟩

public theorem frequent_buffered : ∃ τ σ α C : ℝ, 0 < τ ∧ Short σ τ ∧ Saving α C ∧
    ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ ∃ R f g v w, 0 < R ∧
        Buffered c i f g v R τ σ α C w := by
  obtain ⟨α,C,d⟩ := saving
  obtain ⟨τ,p,l,t⟩ := first_large
  obtain ⟨σ,u⟩ := short_exists p
  refine ⟨τ,σ,α,C,p,u,d,fun c s δ a ↦ frequently_atTop.mpr ?_⟩
  intro n
  obtain ⟨ε,e,b,r⟩ := avoid_finite s a (Finset.range n)
  obtain ⟨R,y,k,_,_,h⟩ := t c s (ε/1024) (by positivity)
  obtain ⟨i,_,f,g,v,w,_,m⟩ := buffered d s h l u
  have z : ‖critical i c‖ < ε := by linarith [m.toVisit.near]
  exact ⟨i,le_of_not_gt (fun j ↦ z.asymm (r _ (Finset.mem_range.mpr j))),
    z.trans_le b,_,_,_,_,_,y,m⟩

public lemma Buffered.margin (b : Buffered c i f g v R τ σ α C w) (d : Saving α C) :
    w^2 ≤ 4 * limit C * (1-‖v‖)^2 := by
  have e : w^2 ≤ 4 * w^α := by
    have p := b.pos
    rcases le_total w 1 with a|a
    · have t := Real.rpow_le_rpow_of_exponent_ge' p.le a
        (show 0 ≤ α by linarith only [d.gt]) d.lt.le
      rw [Real.rpow_two] at t
      linarith only [t,sq_nonneg w]
    have t := Real.one_le_rpow a (show 0 ≤ α by linarith only [d.gt])
    linarith only [t,pow_le_pow_left₀ p.le b.small 2]
  linarith only [e,b.reserve]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
