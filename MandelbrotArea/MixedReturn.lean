module

public import MandelbrotArea.CentralVisit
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
# Simultaneous bounds at arbitrarily deep returns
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

/-- A phase estimate at the preimage of zero together with a derivative estimate at c. -/
public structure Joint (c : ℂ) (i : ℕ) (ε K r : ℝ) (ψ : ℂ → ℂ) : Prop where
  inv : CentralInverse c i r ψ
  off : c ≠ ψ 0
  continues : Continues c i r ψ
  marked : ψ (critical i c) = c
  depth : ‖critical i c‖ ≤ 16*r
  small : r ≤ K * ‖critical i c‖
  mixed : ‖dyn c (i+1)‖ * (1+phaseValue c i (ψ 0)) ^ ε ≤ K
  before : r * ‖dyn c i‖ * (1+phaseValue c i (ψ 0)) ^ ε ≤ K

public lemma joint_visits : ∃ τ σ α C : ℝ, 0 < τ ∧ Short σ τ ∧ Saving α C ∧
    ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ ∃ R f g v w, 0 < R ∧
        Controlled c i f g v R τ σ α C w := by
  obtain ⟨α,C,d⟩ := saving
  obtain ⟨τ,p,l,t⟩ := first_large
  obtain ⟨σ,u⟩ := short_exists p
  refine ⟨τ,σ,α,C,p,u,d,fun c s δ a ↦ frequently_atTop.mpr ?_⟩
  intro n
  obtain ⟨ε,e,b,r⟩ := avoid_finite s a (Finset.range n)
  obtain ⟨R,y,k,_,_,h⟩ := t c s (ε/1024) (by positivity)
  obtain ⟨i,_,f,g,v,w,m⟩ := joint d s h l u
  have z : ‖critical i c‖ < ε := by linarith [m.toVisit.near]
  exact ⟨i,le_of_not_gt (fun j ↦ z.asymm (r _ (Finset.mem_range.mpr j))),
    z.trans_le b,_,_,_,_,_,y,m⟩

variable {w : ℝ}

public lemma Controlled.joint (h : Controlled c i f g v R τ σ α C w)
    (s : InfiniteReturns c) (d : Saving α C) (p : 0 < R) (q : 0 < τ) (u : Short σ τ) :
    Joint c i (exponent α) (64 + 2048 * jointBound α C τ σ) (64*R) (branch f g) := by
  have a := d.jointBound_pos q u
  refine ⟨h.toVisit.round p,?_,h.toVisit.continues,h.toVisit.marked,by linarith [h.toVisit.near],?_,?_,?_⟩
  · rw [h.chart.branch_zero]
    exact h.toVisit.off s
  · linarith [h.comparable s d p q u,mul_nonneg a.le (norm_nonneg (critical i c))]
  · rw [h.chart.branch_zero]
    linarith [h.after d q u]
  rw [h.chart.branch_zero]
  linarith [h.mixed d q u]

/-- Both derivatives are bounded in a single product with a positive power of
    the distortion term that occurs in the parameter estimate. -/
public theorem mixed_return : ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
    ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ ∃ r ψ, Joint c i ε K r ψ := by
  obtain ⟨τ,σ,α,C,q,u,d,t⟩ := joint_visits
  have := d.jointBound_pos q u
  refine ⟨exponent α,64 + 2048 * jointBound α C τ σ,d.exponent_pos,by positivity,?_⟩
  intro c s δ b
  apply (t c s δ b).mono
  rintro i ⟨a,_,_,_,_,_,p,h⟩
  exact ⟨a,_,_,h.joint s d p q u⟩

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
