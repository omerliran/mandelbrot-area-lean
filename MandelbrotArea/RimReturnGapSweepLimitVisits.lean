module

public import MandelbrotArea.RimReturnGapSweepLimitRank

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
# Every accumulation of distinct normalized posts comes from weak visits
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

@[expose] public def visits (c : ℂ) (κ₀ : ι → ℕ) (i : ι) (y : ℂ) (_ : ℝ) :=
  ∃ j ≤ κ₀ i, y = critical j c

public theorem first_step (κ : ℝ) (𝒰 : Ultrafilter ι) (s : InfiniteReturns c)
    (a : 0 < α) (h : ∀ i, u₀ i ≠ 0)
    (m : ∀ i, Base c (κ₀ i) (size α u₀ i)) (t : 1 ≤ T) :
    derivedSet (limits 𝒰 u₀ α T (visits c κ₀)) ⊆
      limits 𝒰 u₀ α T (weak c κ₀ u₀ α κ 0) := by
  intro x f
  by_contra n
  obtain ⟨d,e,r,b,A⟩ := away n
  apply no_cluster (steep_finite 𝒰 s a h m t e) b _ f
  intro z l H ε j θ _
  filter_upwards [H _ (lt_min j b) _ one_pos,A z l] with i V W
  obtain ⟨y,U,D,k,K,rfl⟩ := V
  refine ⟨_,U,D.trans (min_le_left _ _),k,K,rfl,?_⟩
  by_contra! u
  apply W
  refine ⟨_,U,D.trans (min_le_right _ _),k+1,Nat.succ_le_succ K,⟨u.le,?_⟩,∅,by simp⟩
  rw [critical_eq,critical_eq,iterate_succ_apply',dist_self]
  positivity

public theorem rank (t : 1 ≤ T) :
    ∃ J : ℕ, ∀ {ι : Type} (𝒰 : Ultrafilter ι) {c : ℂ} {α : ℝ} {u₀ : ι → ℂ} {κ₀ : ι → ℕ},
      InfiniteReturns c → 0 < α → (∀ i, u₀ i ≠ 0) →
      (∀ i, Base c (κ₀ i) (size α u₀ i)) →
      derivedSet^[J] (limits 𝒰 u₀ α T (visits c κ₀)) = ∅ := by
  let κ := 1/(32768*(T^2+1))
  have p : 0 < κ := by unfold κ; positivity
  have q : 32768*κ ≤ 1 := by unfold κ;field_simp;linarith only [sq_nonneg T]
  have v : 1024*κ*(T^2+1) ≤ 1 := by unfold κ;field_simp;norm_num
  obtain ⟨J,H⟩ := weak_rank t p q v
  refine ⟨J+1,?_⟩
  intro ι 𝒰 c α u₀ κ₀ s a h m
  exact next_derivative (first_step κ 𝒰 s a h m t) (H 𝒰 s a h m)

public lemma rank_subset (w : S ⊆ U) (h : derivedSet^[J] U = ∅) :
    derivedSet^[J] S = ∅ := by
  have a (n : ℕ) : derivedSet^[n] S ⊆ derivedSet^[n] U := by
    induction n with
    | zero => exact w
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact derivedSet_mono _ _ ih
  exact eq_empty_of_subset_empty ((a J).trans_eq h)

end LimitPosts

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
