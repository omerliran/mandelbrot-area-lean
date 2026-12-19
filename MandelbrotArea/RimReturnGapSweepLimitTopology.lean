module

public import MandelbrotArea.RimReturnGapSweepLimitStep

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

public import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset

/-!
# Finite sequences of derived sets and local finiteness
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

namespace LimitPosts
variable {ι : Type} {𝒰 : Ultrafilter ι} {κ₀ : ι → ℕ} {u₀ : ι → ℂ}
  {N J : ℕ} {Q : ι → ℂ → ℝ → Prop}
open scoped Classical

public lemma away_of_finite (h : S.Finite) (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, z ∉ S := by
  have j : x ∈ (S \ {x})ᶜ := fun k ↦ k.2 rfl
  have k := (h.sdiff (t:={x})).isClosed.isOpen_compl.mem_nhds j
  filter_upwards [mem_nhdsWithin_of_mem_nhds k,eventually_mem_nhdsWithin] with z a b c
  exact a ⟨c,b⟩

public lemma no_cluster (h : S.Finite) (p : 0 < r) (m : ∀ z ∈ ball x r, z ∈ U → z ∈ S) :
    x ∉ derivedSet U := by
  rw [mem_derivedSet,accPt_iff_frequently_nhdsNE,not_frequently]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x p),away_of_finite h x]
    with z b d t
  exact d (m z b t)

public lemma discrete_countable (h : ∀ x ∈ S, x ∉ derivedSet S) : S.Countable := by
  have w : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]
    intro x m
    by_contra n
    exact h x m ⟨n⟩
  let := isDiscrete_iff_discreteTopology.mp w
  exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete

public lemma countable_step (h : (derivedSet S).Countable) : S.Countable := by
  have k : (S \ derivedSet S).Countable :=
    discrete_countable fun _ a b ↦ a.2 (derivedSet_mono _ _ sdiff_subset b)
  exact (k.union h).mono (fun x m ↦ (em (x ∈ derivedSet S)).elim Or.inr
    (fun w ↦ Or.inl ⟨m,w⟩))

public theorem countable_of_empty (h : derivedSet^[N] S = ∅) : S.Countable := by
  induction N generalizing S with
  | zero =>
    change S = ∅ at h
    rw [h]
    exact countable_empty
  | succ n ih => exact countable_step (ih h)

public lemma next_derivative (h : derivedSet S ⊆ U) (p : derivedSet^[N] U = ∅) :
    derivedSet^[N+1] S = ∅ := by
  have a (m : ℕ) : derivedSet^[m] (derivedSet S) ⊆ derivedSet^[m] U := by
    induction m with
    | zero => exact h
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact derivedSet_mono _ _ ih
  exact eq_empty_of_subset_empty (p ▸ a N : derivedSet^[N] (derivedSet S) ⊆ ∅)

end LimitPosts

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
