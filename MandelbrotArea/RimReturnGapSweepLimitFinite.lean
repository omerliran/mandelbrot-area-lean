module

public import MandelbrotArea.RimReturnGapSweepLimitBound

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
# Finite limits from bounds uniform in the separation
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

/-- Use the complex scale for the normalized positions and the
positive length for the inverse disks. -/
@[expose] public def size (α : ℝ) (u₀ : ι → ℂ) (i : ι) := α*‖u₀ i‖

@[expose] public def occurs (u₀ : ι → ℂ) (α T : ℝ) (Q : ι → ℂ → ℝ → Prop)
    (x : ℂ) (ε θ : ℝ) (i : ι) :=
  ∃ y : ℂ, (size α u₀ i ≤ ‖y‖ ∧ ‖y‖ ≤ T*size α u₀ i) ∧
    dist (y/u₀ i) x ≤ ε ∧ Q i y θ

@[expose] public def limits (𝒰 : Ultrafilter ι) (u₀ : ι → ℂ) (α T : ℝ)
    (Q : ι → ℂ → ℝ → Prop) : Set ℂ :=
  {x | ∀ ε : ℝ, 0 < ε → ∀ θ : ℝ, 0 < θ →
    ∀ᶠ i in (𝒰:Filter ι), occurs u₀ α T Q x ε θ i}

/-- The cutoff for the error may deteriorate arbitrarily as the
separation shrinks. The number of allowed points stays fixed. -/
public theorem finite (𝒰 : Ultrafilter ι) (a : 0 < α) (h : ∀ i, u₀ i ≠ 0)
    (g : ∀ R : ℝ, 0 < R → ∃ θ : ℝ, 0 < θ ∧ ∀ (i : ι) (Y : Fin (J+1) → ℂ),
      (∀ j, size α u₀ i ≤ ‖Y j‖ ∧ ‖Y j‖ ≤ T*size α u₀ i) →
      (∀ x y, x ≠ y → R*size α u₀ i ≤ dist (Y x) (Y y)) →
      (∀ j, Q i (Y j) θ) → False) :
    (limits 𝒰 u₀ α T Q).Finite := by
  by_contra w
  let V := Set.Infinite.natEmbedding _ w
  let F : Fin (J+1) → ℂ := fun i ↦ (V i.val).val
  obtain ⟨d,p,H⟩ := NearlyNeutral.separated (S:=Finset.univ) (Z:=F) a
    (fun x _ y _ e q ↦ e (Fin.ext (V.injective (Subtype.ext q))))
  obtain ⟨θ,l,K⟩ := g (d/2) (half_pos p)
  have m : ∀ᶠ i in (𝒰:Filter ι), ∀ j, occurs u₀ α T Q (F j) (d*α/4) θ i :=
    eventually_all.mpr fun j ↦ (V j.val).property _ (by positivity) _ l
  obtain ⟨i,r⟩ := m.exists
  choose Y A D B using r
  refine K i _ A ?_ B
  intro x y u
  have k := H x (Finset.mem_univ _) y (Finset.mem_univ _) u
  have t : d/2*α ≤ dist (Y x/u₀ i) (Y y/u₀ i) := by
    linarith only [k,D x,D y,dist_comm (F x) (Y x/u₀ i),
      dist_triangle (F x) (Y x/u₀ i) (F y),dist_triangle (Y x/u₀ i) (Y y/u₀ i) (F y)]
  rw [dist_eq_norm,← sub_div,norm_div,← dist_eq_norm,le_div_iff₀ (norm_pos_iff.mpr (h i))] at t
  rwa [size,← mul_assoc]

end LimitPosts

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
