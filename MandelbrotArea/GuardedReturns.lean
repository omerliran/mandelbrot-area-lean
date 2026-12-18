module

public import MandelbrotArea.RimMass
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
# Joint inverse, clearance and energy at the same arbitrarily small returns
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

public structure Guarded (c : ℂ) (i : ℕ) (κ β : ℝ) : Prop where
  positive : 0 < mass c i κ β
  one : mass c i κ β ≤ 1
  disk : ClearDisk c i (mass c i κ β * ‖critical i c‖^2)
  control : ∀ B : ℝ, 0 < B →
    ∑ j ∈ Finset.range i, (mass c i κ β ^ 4 * ‖critical i c‖^2 * density c B j)^2 ≤ 110976

variable {w : ℝ}

public lemma Buffered.guarded (h : Buffered c i f g v R τ σ α C w)
    (s : InfiniteReturns c) (ds : Saving α C) (p : 0 < R) (qt : 0 < τ) (us : Short σ τ) :
    Guarded c i (coefficient α C τ σ) (rate α) := by
  have a := norm_pos_iff.mpr (s.no_center i)
  have t := mass_pos s (ds.coefficient_pos qt us) (rate α) i
  obtain ⟨m,y,z⟩ := h.three ds qt us
  refine ⟨t,m,(h.clearDisk s ds qt us).shrink (by positivity)
    (mul_le_mul_of_nonneg_right y (sq_nonneg _)),fun B b ↦ ?_⟩
  refine le_trans (Finset.sum_le_sum ?_) (h.energy ds p qt us s b)
  intro j _
  exact pow_le_pow_left₀ (by unfold density; positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z (sq_nonneg _))
      (by unfold density; positivity)) _

public theorem guarded_returns : ∃ κ β ε K : ℝ, 0 < κ ∧ 0 < β ∧ 0 < ε ∧ 0 < K ∧
    ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ Guarded c i κ β ∧ ∃ φ, Paired c i ε K φ := by
  obtain ⟨τ,σ,α,C,q,u,d,t⟩ := frequent_buffered
  refine ⟨coefficient α C τ σ,rate α,exponent α,twinBound α C τ σ,
    d.coefficient_pos q u,d.rate_pos,d.exponent_pos,d.twinBound_pos q u,?_⟩
  intro c s δ b
  apply (t c s δ b).mono
  rintro i ⟨a,_,_,_,_,_,p,h⟩
  exact ⟨a,h.guarded s d p q u,h.pair s d p q u⟩

public lemma Guarded.earlier (h : Guarded c i κ β) (s : InfiniteReturns c) (l : j ≤ i) :
    mass c i κ β * ‖critical i c‖^2 < 36 * ‖critical j c‖^2 ∧
    mass c i κ β * ‖critical i c‖^2 * ‖dyn c j‖ ≤ 4 * ‖critical j c‖ :=
  ⟨h.disk.size s l,h.disk.slope l⟩

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
