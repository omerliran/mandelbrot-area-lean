module

public import MandelbrotArea.RimReturnGapSweepLimitFinite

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
# Two classes with only finitely many limiting positions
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

@[expose] public def regular (c : ℂ) (κ₀ : ι → ℕ) (u₀ : ι → ℂ)
    (α κ : ℝ) (l : ℕ) (β : ℝ) (i : ι) (y : ℂ) (θ : ℝ) :=
  Sweep.Nearby c (quad c y) (κ₀ i) (size α u₀ i) κ l β θ

@[expose] public def steep (c : ℂ) (κ₀ : ι → ℕ) (δ : ℝ) (i : ι) (y : ℂ) (_ : ℝ) :=
  ∃ j ≤ κ₀ i, y = critical j c ∧ δ ≤ ‖dyn c (j+1)‖

@[expose] public def weak (c : ℂ) (κ₀ : ι → ℕ) (u₀ : ι → ℂ)
    (α κ : ℝ) (l : ℕ) (i : ι) (y : ℂ) (θ : ℝ) :=
  ∃ j ≤ κ₀ i+1, AtPoint c (quad c y) j (size α u₀ i) θ ∧
    High c (κ₀ i) (size α u₀ i) κ l j

public theorem regular_finite (𝒰 : Ultrafilter ι) (s : InfiniteReturns c)
    (a : 0 < α) (h : ∀ i, u₀ i ≠ 0)
    (m : ∀ i, Base c (κ₀ i) (size α u₀ i)) (t : 1 ≤ T)
    (p : 0 < κ) (q : κ < 1) (b : 0 < β) (v : 16*β ≤ 1) (l : ℕ) :
    (limits 𝒰 u₀ α T (regular c κ₀ u₀ α κ l β)).Finite := by
  obtain ⟨J,A⟩ := regular_bound t p q b v
  apply finite 𝒰 a h (J:=J)
  intro R r
  obtain ⟨θ,e,H⟩ := A R r
  exact ⟨θ,e,fun i _ ↦ H (l:=l) (m i) s⟩

public theorem steep_finite (𝒰 : Ultrafilter ι) (s : InfiniteReturns c)
    (a : 0 < α) (h : ∀ i, u₀ i ≠ 0)
    (m : ∀ i, Base c (κ₀ i) (size α u₀ i)) (t : 1 ≤ T)
    (p : 0 < δ) : (limits 𝒰 u₀ α T (steep c κ₀ δ)).Finite := by
  obtain ⟨J,A⟩ := strong t p
  apply finite 𝒰 a h (J:=J)
  intro R r
  refine ⟨1,one_pos,?_⟩
  intro i Y F D V
  choose Z W G E using V
  have z : Injective Z := by
    intro x y e
    by_contra u
    have M := D x y u
    rw [G x,G y,e,dist_self] at M
    exact (mul_pos r (m i).pos).not_ge M
  have j := A (m i) s (I:=Finset.univ.image Z) (by
    intro x u
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp u
    exact ⟨W y,(G y) ▸ (F y).2,E y⟩)
  rw [Finset.card_image_of_injective _ z,Finset.card_univ,Fintype.card_fin] at j
  omega

end LimitPosts

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
