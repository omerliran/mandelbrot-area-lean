module

public import MandelbrotArea.RimReturnGapSweepLimitTopology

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
# A uniform finite bound on the number of accumulation steps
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

public theorem weak_step (𝒰 : Ultrafilter ι) (s : InfiniteReturns c)
    (a : 0 < α) (h : ∀ i, u₀ i ≠ 0)
    (m : ∀ i, Base c (κ₀ i) (size α u₀ i)) (t : 1 ≤ T)
    (p : 0 < κ) (q : 32768*κ ≤ 1) (v : 1024*κ*(T^2+1) ≤ 1) (l : ℕ) :
    derivedSet (limits 𝒰 u₀ α T (weak c κ₀ u₀ α κ l)) ⊆
      limits 𝒰 u₀ α T (weak c κ₀ u₀ α κ (l+1)) := by
  intro x f
  by_contra n
  obtain ⟨d,e,r,b,A⟩ := away n
  let β := min 1 d / 1024
  have j : 0 < β := by unfold β; positivity
  have k : 16*β ≤ 1 := by unfold β; linarith only [min_le_left 1 d]
  have z : 1024*β ≤ d := by unfold β; linarith only [min_le_right 1 d]
  apply no_cluster (regular_finite 𝒰 s a h m t p (by linarith only [q]) j k l) b _ f
  exact fun y g ↦ promote s m t p q v e b j z (A y g)

/-- A bound on the number of labels gives a bound on the number
of iterations of the derived set, uniformly in the ultrafilter. -/
public theorem weak_rank (t : 1 ≤ T) (p : 0 < κ) (q : 32768*κ ≤ 1)
    (v : 1024*κ*(T^2+1) ≤ 1) :
    ∃ J : ℕ, ∀ {ι : Type} (𝒰 : Ultrafilter ι) {c : ℂ} {α : ℝ} {u₀ : ι → ℂ} {κ₀ : ι → ℕ},
      InfiniteReturns c → 0 < α → (∀ i, u₀ i ≠ 0) →
      (∀ i, Base c (κ₀ i) (size α u₀ i)) →
      derivedSet^[J] (limits 𝒰 u₀ α T (weak c κ₀ u₀ α κ 0)) = ∅ := by
  obtain ⟨J,H⟩ := Base.label_ceiling p (by linarith only [q])
  refine ⟨J,?_⟩
  intro ι 𝒰 c α u₀ κ₀ s a h m
  have F (n l : ℕ) (b : J ≤ n+l) :
      derivedSet^[n] (limits 𝒰 u₀ α T (weak c κ₀ u₀ α κ l)) = ∅ := by
    induction n generalizing l with
    | zero =>
      apply Set.eq_empty_of_forall_notMem
      intro z w
      obtain ⟨i,_,_,_,_,_,_,I,u,D⟩ := (w _ one_pos _ one_pos).exists
      have j := H (m i) s (I:=I) (fun j d ↦ (D j d).2)
      omega
    | succ n ih =>
      exact next_derivative (weak_step 𝒰 s a h m t p q v l) (ih (l+1) (by omega))
  exact F J 0 le_rfl

end LimitPosts

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
