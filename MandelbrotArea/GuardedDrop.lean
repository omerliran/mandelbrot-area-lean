module

public import MandelbrotArea.RimFormer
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
# Drop in preimage distances forces separation of the last critical return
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

open Visits.Punctures Visits.Punctures.Preimages

public structure Sample (c : ℂ) (i : ℕ) (κ β L : ℝ) : Prop extends Guarded c i κ β where
  former : ∀ j < i, ∃ y, Earlier c i y ∧
    mass c i κ β ^ 4 * dist y c ≤ L * ‖critical j c‖^2

variable {w : ℝ}

public lemma Buffered.sample (h : Buffered c i f g v R τ σ α C w)
    (s : InfiniteReturns c) (ds : Saving α C) (p : 0 < R) (qt : 0 < τ) (us : Short σ τ) :
    Sample c i (coefficient α C τ σ) (rate α) (formerCost C) := by
  have m := mass_pos s (ds.coefficient_pos qt us) (rate α) i
  refine ⟨h.guarded s ds p qt us,fun j l ↦ ?_⟩
  obtain ⟨y,t,r⟩ := h.former ds l
  have k : discount C τ σ ≤ 1/2 := min_le_left _ _
  have e := (h.weighted ds qt us).trans (mul_le_of_le_one_left h.pos.le (by linarith))
  exact ⟨y,t,(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ m.le e 4) dist_nonneg).trans r⟩

public theorem samples : ∃ κ β L ε K : ℝ, 0 < κ ∧ 0 < β ∧ 0 < L ∧ 0 < ε ∧ 0 < K ∧
    ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ Sample c i κ β L ∧ ∃ φ, Paired c i ε K φ := by
  obtain ⟨τ,σ,α,C,q,u,d,t⟩ := frequent_buffered
  have : 0 < limit C := by linarith only [d.limit_large]
  refine ⟨coefficient α C τ σ,rate α,formerCost C,exponent α,twinBound α C τ σ,
    d.coefficient_pos q u,d.rate_pos,by unfold formerCost; positivity,
    d.exponent_pos,d.twinBound_pos q u,?_⟩
  intro c s δ b
  apply (t c s δ b).mono
  rintro i ⟨a,_,_,_,_,_,p,h⟩
  exact ⟨a,h.sample s d p q u,h.pair s d p q u⟩

public lemma Sample.deep (h : Sample c i κ β L) (p : 0 < L) (u : 0 < B)
    (a : L*C^2 ≤ B * mass c i κ β ^ 5) (k : Drop c i B) :
    Contacts.Deep c i C := by
  intro j l
  obtain ⟨y,t,m⟩ := h.former j l
  obtain ⟨x,e,b⟩ := k
  have r : mass c i κ β * ‖critical i c‖^2 ≤ dist x c :=
    le_of_not_gt fun w ↦ h.disk.avoids _ le_rfl _ (mem_ball.mpr w) e
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ p
  have v := h.positive
  linarith only [m,mul_le_mul_of_nonneg_left (b y t) (show 0 ≤ mass c i κ β ^ 4 by positivity),
    mul_le_mul_of_nonneg_right a (sq_nonneg ‖critical i c‖),
    mul_le_mul_of_nonneg_left r (show 0 ≤ B * mass c i κ β ^ 4 by positivity)]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
