module

public import MandelbrotArea.RimReturnGapMomentChain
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
# Intermediate values of finite displacement maxima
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

public lemma reach {G : ℕ → ℂ → ℝ} (p : 0 < ε) (l : i ≤ n)
    (a : ∀ j, Continuous (G j)) (u : IsPreconnected S) (x₀ : x ∈ S) (y₀ : y ∈ S)
    (b : ∀ j, i ≤ j → j ≤ n → G j x = 0) (h : ε ≤ G i y) :
    ∃ z ∈ S, ∃ q, i ≤ q ∧ q ≤ n ∧ G q z = ε ∧ ∀ k, i ≤ k → k ≤ n → G k z ≤ ε := by
  let I := Finset.Icc i n
  have m : i ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, l⟩
  have s : I.Nonempty := ⟨i,m⟩
  have t : ContinuousOn (I.sup' s G) S :=
    ContinuousOn.finset_sup' s (fun j _ ↦ (a j).continuousOn)
  have U : I.sup' s G x ≤ ε := by
    rw [Finset.sup'_apply, Finset.sup'_le_iff]
    intro j e
    obtain ⟨f,r⟩ := Finset.mem_Icc.mp e
    rw [b _ f r]
    exact p.le
  have V : ε ≤ I.sup' s G y := by
    rw [Finset.sup'_apply]
    exact h.trans (Finset.le_sup' (fun j ↦ G j y) m)
  obtain ⟨z,z₀,e⟩ := u.intermediate_value x₀ y₀ t ⟨U,V⟩
  rw [Finset.sup'_apply] at e
  obtain ⟨q,q₀,q₁⟩ := Finset.exists_mem_eq_sup' s (fun j ↦ G j z)
  obtain ⟨f,r⟩ := Finset.mem_Icc.mp q₀
  exact ⟨z,z₀,q,f,r,q₁.symm.trans e,fun k k₀ k₁ ↦
    (Finset.le_sup' (fun j ↦ G j z) (Finset.mem_Icc.mpr ⟨k₀,k₁⟩)).trans e.le⟩

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
