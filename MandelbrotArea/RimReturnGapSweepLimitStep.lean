module

public import MandelbrotArea.RimReturnGapSweepLimitStrata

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
# Accumulation of weak visits forces an additional shorter label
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

/-- A failed approximation persists throughout a smaller neighborhood. -/
public lemma away (h : x ∉ limits 𝒰 u₀ α T Q) :
    ∃ d : ℝ, 0 < d ∧ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball x r,
      ∀ᶠ i in (𝒰:Filter ι), ¬occurs u₀ α T Q z r d i := by
  change ¬∀ ε : ℝ, 0 < ε → ∀ θ : ℝ, 0 < θ →
    ∀ᶠ i in (𝒰:Filter ι), occurs u₀ α T Q x ε θ i at h
  simp only [not_forall] at h
  obtain ⟨ε,p,d,t,w⟩ := h
  refine ⟨d,t,ε/2,half_pos p,?_⟩
  intro z q
  filter_upwards [Ultrafilter.eventually_not.mpr w] with i n u
  obtain ⟨y,m,l,b⟩ := u
  exact n ⟨y,m,by linarith only [l,mem_ball.mp q,dist_triangle (y/u₀ i) z x],b⟩

public lemma promote (s : InfiniteReturns c) (m : ∀ i, Base c (κ₀ i) (size α u₀ i))
    (t : 1 ≤ T) (p : 0 < κ) (q : 32768*κ ≤ 1) (v : 1024*κ*(T^2+1) ≤ 1)
    (f : 0 < d) (r₁ : 0 < r) (b : 0 < β) (a : 1024*β ≤ d)
    (o : ∀ᶠ i in (𝒰:Filter ι), ¬occurs u₀ α T (weak c κ₀ u₀ α κ (l+1)) x r d i)
    (u : x ∈ limits 𝒰 u₀ α T (weak c κ₀ u₀ α κ l)) :
    x ∈ limits 𝒰 u₀ α T (regular c κ₀ u₀ α κ l β) := by
  intro ε e θ j
  let σ := min θ (min 1 (d/2))
  have i : 0 < σ := by unfold σ; positivity
  have k : σ ≤ θ := min_le_left _ _
  have w : σ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have g : σ ≤ d/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η,y,_,A⟩ := refine_point (one_le_pow₀ t) p q v b i w
  filter_upwards [u _ (lt_min e r₁) _ y,o] with n h z
  obtain ⟨Y,F,D,h,H,V,X⟩ := h
  rcases A (m n) s H V (bound F.2) X with ⟨Q,Z,R,S,J⟩|⟨j,L,W,G,U⟩
  · exact ⟨Y,F,D.trans (min_le_left _ _),Q,Z,R.mono k,
      S.trans (mul_le_mul_of_nonneg_right k (sq_nonneg _)),J⟩
  apply (z ?_).elim
  refine ⟨Y,F,D.trans (min_le_right _ _),j,L.trans H,⟨G.trans a,?_⟩,W⟩
  exact U.trans (mul_le_mul_of_nonneg_right (by linarith only [g,a,b]) (sq_nonneg _))

end LimitPosts

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
