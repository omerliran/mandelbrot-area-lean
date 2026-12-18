module

public import MandelbrotArea.RimReturnGapNearTracked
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
# A positive-mass subfamily with one tracked periodic point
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

public theorem fiber {ι : Type} [Nonempty ι] {P : ℕ → ι → Prop} {w : ℕ → ℝ}
    (u : ∀ i ∈ I, ∃ y, P i y)
    (l : ∀ V : Finset ι, (∀ y ∈ V, ∃ i ∈ I, P i y) → V.card ≤ N)
    (v : ∀ i ∈ I, 0 ≤ w i) (p : 0 < ∑ i ∈ I, w i) :
    ∃ y : ι, ∃ V : Finset ℕ, V ⊆ I ∧ V.Nonempty ∧
      (∑ i ∈ I, w i) ≤ ((N:ℝ)+1)*(∑ i ∈ V, w i) ∧ ∀ i ∈ V, P i y := by
  classical
  choose! g h using u
  let J := I.image g
  have L : J.card ≤ N := by
    apply l
    intro y m
    obtain ⟨i,o,rfl⟩ := Finset.mem_image.mp m
    exact ⟨i,o,h i o⟩
  have W : I.Nonempty := by
    by_contra! t
    rw [t,Finset.sum_empty] at p
    exact p.false
  let F := fun y ↦ ∑ i ∈ I.filter (fun j ↦ g j = y), w i
  obtain ⟨y,r,U⟩ := J.exists_max_image F (W.image _)
  obtain ⟨i,a,b⟩ := Finset.mem_image.mp r
  have G : 0 ≤ F y := Finset.sum_nonneg fun j m ↦ v j (Finset.mem_filter.mp m).1
  refine ⟨y,I.filter (fun j ↦ g j = y),Finset.filter_subset _ _,
    ⟨i,Finset.mem_filter.mpr ⟨a,b⟩⟩,?_,?_⟩
  · have A : (∑ i ∈ I, w i) = ∑ z ∈ J, F z := by
      unfold F
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j x ↦ by simp [Finset.mem_image_of_mem g x,J])
    have D := Finset.sum_le_sum U
    rw [Finset.sum_const,nsmul_eq_mul] at D
    have C : (J.card:ℝ) ≤ N := by exact_mod_cast L
    exact (A.le.trans D).trans (mul_le_mul_of_nonneg_right (by linarith only [C]) G)
  intro j m
  obtain ⟨t,rfl⟩ := Finset.mem_filter.mp m
  exact h j t

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
