module

public import MandelbrotArea.RimReturnGapNearWeakCover
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# Synchronizing the covering times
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace NearlyNeutral
variable {N : ℕ}

public lemma added {S : Finset ℕ} (h : ∀ q ∈ S, V ⊆ f^[m*q] '' V) :
    V ⊆ f^[∑ q ∈ S, m*q] '' V := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S e ih =>
    rw [Finset.sum_insert e,iterate_add,image_comp]
    exact (h i (Finset.mem_insert_self _ _)).trans
      (image_mono (ih (fun q u ↦ h q (Finset.mem_insert_of_mem u))))

public theorem together {S : Finset ℕ} {X : ℕ → Set ℂ}
    (m₀ : 0 < m) (n : 0 < N) (s : S.card ≤ N) (p : ∀ q ∈ S, 0 < q) (a : I.Nonempty)
    (u : ∀ i ∈ I, X i ⊆ V)
    (h : ∀ i ∈ I, ∃ q ∈ S, N*b*(m*q) ≤ k ∧ V ⊆ f^[m*q] '' X i) :
    ∃ j : ℕ, 0 < j ∧ b*j ≤ k ∧ ∀ i ∈ I, V ⊆ f^[j] '' X i := by
  classical
  let P := S.filter (fun q ↦ N*b*(m*q) ≤ k ∧ ∃ i ∈ I, V ⊆ f^[m*q] '' X i)
  have D (q) (v : q ∈ P) : V ⊆ f^[m*q] '' V := by
    obtain ⟨_,_,i,j,t⟩ := Finset.mem_filter.mp v
    exact t.trans (image_mono (u i j))
  have W (i) (j : i ∈ I) : ∃ q ∈ P, V ⊆ f^[m*q] '' X i := by
    obtain ⟨q,Q,l,Y⟩ := h i j
    exact ⟨q,Finset.mem_filter.mpr ⟨Q,l,i,j,Y⟩,Y⟩
  refine ⟨∑ q ∈ P, m*q,?_,?_,?_⟩
  · obtain ⟨i,j⟩ := a
    obtain ⟨q,Q,_⟩ := W i j
    exact (Nat.mul_pos m₀ (p q (Finset.mem_filter.mp Q).1)).trans_le
      (Finset.single_le_sum (f:=fun q ↦ m*q) (fun _ _ ↦ Nat.zero_le _) Q)
  · apply le_of_mul_le_mul_left _ n
    rw [← mul_assoc,Finset.mul_sum]
    have l := Finset.sum_le_card_nsmul P (fun q ↦ N*b*(m*q)) k
      (fun q v ↦ (Finset.mem_filter.mp v).2.1)
    rw [smul_eq_mul] at l
    exact l.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans s))
  intro i j
  obtain ⟨q,Q,Y⟩ := W i j
  have G := added (S:=P.erase q) (fun r v ↦ D r (Finset.mem_of_mem_erase v))
  rw [← Finset.sum_erase_add _ _ Q,iterate_add,image_comp]
  exact G.trans (image_mono Y)

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
