module

public import MandelbrotArea.TwinWeights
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
# Comparing a critical return to a return in the opposite direction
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

@[expose] public def spanRadius (c : ℂ) (i : ℕ) := ‖critical i c‖/16

/-- The iterate of 0 returns to the scale A = |Pᵢ|. For the same duration,
    the preimage φ(0) comes with a univalent branch of radius A/16. -/
public structure Paired (c : ℂ) (i : ℕ) (ε K : ℝ) (φ : ℂ → ℂ) : Prop where
  inv : CentralInverse c (i+1) (spanRadius c i) φ
  bound : ‖dyn c (i+1)‖ * twinSize c i (φ 0) ^ ε ≤ K
  link : ∃ r ψ L, Joint c i ε L r ψ ∧ quad c (φ 0) = ψ 0

variable {w : ℝ}

public lemma Controlled.pair (h : Controlled c i f g v R τ σ α C w)
    (s : InfiniteReturns c) (d : Saving α C) (p : 0 < R) (q : 0 < τ) (u : Short σ τ) :
    ∃ φ, Paired c i (exponent α) (twinBound α C τ σ) φ := by
  have j := h.joint s d p q u
  have a := norm_pos_iff.mpr (s.no_center i)
  obtain ⟨φ,l,b⟩ := extend_inverse j.inv (by positivity : 0 < ‖critical i c‖/16)
    (by linarith [j.depth]) (by linarith)
  exact ⟨φ,l,h.twin s d p q u (b.trans h.chart.branch_zero),_,_,_,j,b⟩

public lemma Paired.lower (h : Paired c i ε L φ) :
    ‖critical i c‖ ≤ 64 * ‖φ 0‖ * ‖mulAt c (φ 0) (i+1)‖ := by
  have b := inverse_scale h.inv
  unfold spanRadius at b
  linarith

public lemma Paired.returns (h : Paired c i ε L φ) : (quad c)^[i+1] (φ 0) = 0 :=
  h.inv.inv 0 (mem_ball_self h.inv.pos)

public lemma Paired.forward (h : Paired c i ε L φ) (e : 0 < ε) : ‖dyn c (i+1)‖ ≤ L :=
  (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow
    (twinSize_one _ _ _) e.le)).trans h.bound

public theorem twin_returns : ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
    ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ ∃ φ, Paired c i ε K φ := by
  obtain ⟨τ,σ,α,C,q,u,d,t⟩ := joint_visits
  refine ⟨exponent α,twinBound α C τ σ,d.exponent_pos,d.twinBound_pos q u,?_⟩
  intro c s δ b
  apply (t c s δ b).mono
  rintro i ⟨a,_,_,_,_,_,p,h⟩
  exact ⟨a,h.pair s d p q u⟩

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
