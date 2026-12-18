module

public import MandelbrotArea.RimReturnGapMomentMax
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# First sharp reciprocal displacement on a connected crossing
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
namespace ReverseMoment
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma first_le (s : c ∉ attracting) (p : 0 < ε) (u : i < n)
    (b : 16*squares c i n ≤ ε^2) : 1 ≤ ‖offset c (i+1) (i+1) c‖*ε := by
  have h := congrArg norm (initial s i)
  rw [norm_mul,norm_mul,norm_neg,norm_one] at h
  norm_num at h
  rw [← h]
  exact mul_le_mul_of_nonneg_left (small_weight p b le_rfl u) (norm_nonneg _)

public theorem cross (s : c ∉ attracting) (p : 0 < ε) (u : i < n)
    (b : 16*squares c i n ≤ ε^2)
    (h : IsPreconnected S) (a : critical (i+1) c ∈ S) (d : c ∈ S) :
    ∃ z ∈ S, ∃ q, i+1 ≤ q ∧ q ≤ n ∧ offset c (i+1) n z ≠ 0 ∧
      ‖(offset c (i+1) n z)⁻¹ + tail c q n‖ ≤ 2*ε := by
  let G : ℕ → ℂ → ℝ := fun k z ↦ ‖offset c (i+1) k z‖*ε
  have T (k : ℕ) : Continuous (G k) := (continuous c (i+1) k).norm.mul continuous_const
  have Z (k : ℕ) (l : i+1 ≤ k) (_ : k ≤ n) : G k (critical (i+1) c) = 0 := by
    simp [G,base l]
  obtain ⟨z,m,q,l,r,e,t⟩ := reach (G:=G) one_pos u T h a d Z (first_le s p u b)
  change ‖offset c (i+1) q z‖*ε = 1 at e
  have D : offset c (i+1) q z ≠ 0 := by
    intro j
    simp [j] at e
  have U : 16*squares c q n ≤ ε^2 := by
    linarith only [b,less c n (Nat.le_of_succ_le l)]
  obtain ⟨x,y⟩ := chain s p l r U D (fun k a d ↦ t k (l.trans a) d.le)
  refine ⟨z,m,q,l,r,x,?_⟩
  have E : ‖(offset c (i+1) q z)⁻¹‖ = ε := by
    rw [norm_inv]
    exact inv_eq_of_mul_eq_one_right e
  apply le_trans (norm_le_norm_sub_add _ ((offset c (i+1) q z)⁻¹))
  rw [E]
  apply le_of_mul_le_mul_right _ p
  linarith only [U,y,sq_nonneg ε]

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
