module

public import MandelbrotArea.RimReturnGapFoldForced
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A mixed count and sum estimate for retained and discarded folds
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace FoldScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma level_nonneg (a : 0 ≤ A) (b : 0 ≤ B) :
    0 ≤ level A B := by unfold level; positivity

public lemma level_mono (a : 0 ≤ A) (h : C ≤ B) : level A C ≤ level A B :=
  div_le_div_of_nonneg_right (min_le_min_left _ h) (by positivity)

public lemma translated (p : 0 ≤ A) (d : 0 ≤ D) (v : B^2 ≤ A*(A+D))
    (q : 0 ≤ τ) : (B+τ)^2 ≤ (A+τ)*(A+τ+D) := by
  linarith only [v,mul_le_mul_of_nonneg_right (linear p d v) q]

@[expose] public def Shift (c : ℂ) (ρ A L x : ℝ) (I : Finset ℕ) :=
  ∀ (J : Finset ℕ) (τ : ℝ), 0 ≤ τ →
    level A (x+τ) ^ (2^(I ∩ J).card : ℕ) ≤
      level A (L+τ + ∑ i ∈ I \ J, ρ*rate c i/2)

public lemma shift_empty (c : ℂ) (ρ A L : ℝ) : Shift c ρ A L L ∅ := by
  intro J τ _
  simp

public lemma Shift.insert (s : Shift c ρ A L B I) (e : j ∉ I) (t : 0 ≤ ρ)
    (a : 0 ≤ A) (u : ρ*rate c j ≤ A)
    (b : 0 ≤ B) (d : 0 ≤ D) (h : D^2 ≤ B*(B+ρ*rate c j)) :
    Shift c ρ A L D (insert j I) := by
  intro J τ l
  have v := mul_nonneg t (rate_nonneg c j)
  by_cases r : j ∈ J
  · have W := translated b v h l
    rw [Finset.insert_inter_of_mem r,Finset.card_insert_of_notMem
      (show j ∉ I ∩ J from fun z ↦ e (Finset.mem_inter.mp z).1),pow_succ',pow_mul,
      Finset.insert_sdiff_of_mem _ r]
    exact (pow_le_pow_left₀ (sq_nonneg _)
      (square_level u a (add_nonneg b l) (add_nonneg d l) W) _).trans (s J τ l)
  have P : D+τ ≤ B+(τ+ρ*rate c j/2) := by linarith only [linear b v h]
  rw [Finset.insert_inter_of_notMem r,Finset.insert_sdiff_of_notMem _ r,
    Finset.sum_insert (show j ∉ I \ J from fun z ↦ e (Finset.mem_sdiff.mp z).1),
    ← add_assoc (L+τ),add_assoc L τ]
  exact (pow_le_pow_left₀ (level_nonneg a (add_nonneg d l)) (level_mono a P) _).trans
    (s J _ (add_nonneg l (div_nonneg v (by norm_num))))

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
