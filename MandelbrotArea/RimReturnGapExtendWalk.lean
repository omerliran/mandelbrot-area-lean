module

public import MandelbrotArea.RimReturnGapExtendStep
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
# Uniform propagation away from the one exceptional value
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

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public theorem walk (a : 0 < α) (b : 1024*α ≤ 1)
    (h : 1024*α ≤ δ/4096) (m : ℕ) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε ∧
      ∀ {c x y z w : ℂ} {q : ℕ} {L : ℝ} {S : Set ℂ}, 0 < L →
        Avoiding c x y q L δ → Attached c x z q L δ →
        (∀ u ∈ S, dist u x ≤ δ*L^2/8192) → (∀ u ∈ S, 2048*(α*L^2) ≤ dist y u) →
        Circuit.linked S (α*L^2) z m w → w ∈ S → Disk c z q L α θ →
          Attached c x w q L δ ∧ Disk c w q L α ε := by
  induction m generalizing ε with
  | zero =>
    refine ⟨ε,e,le_rfl,?_⟩
    intro c x y z w q L S _ _ G _ _ E _ d
    have f : w = z := E
    exact f.symm ▸ And.intro G d
  | succ m ih =>
    obtain ⟨d,v,l,H⟩ := step a b h e
    obtain ⟨θ,t,u,I⟩ := ih v
    refine ⟨θ,t,u.trans l,?_⟩
    intro c x y z w q L S p F G U V E r D
    rcases E with k|⟨j,M,N,O⟩
    · obtain ⟨P,W⟩ := I p F G U V k r D
      exact ⟨P,W.mono l le_rfl⟩
    obtain ⟨P,W⟩ := I p F G U V O M D
    exact H p F P (U j M) (V j M) N W

public theorem travel (a : 0 < α) (b : 1024*α ≤ 1)
    (h : 1024*α ≤ δ/4096) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε ∧
      ∀ {c x y z w : ℂ} {q : ℕ} {L : ℝ} {S : Set ℂ}, 0 < L →
        Avoiding c x y q L δ → Attached c x z q L δ →
        (∀ u ∈ S, dist u x ≤ δ*L^2/8192) → (∀ u ∈ S, 2048*(α*L^2) ≤ dist y u) →
        IsPreconnected S → z ∈ S → w ∈ S → Disk c z q L α θ →
          Disk c w q L α ε := by
  obtain ⟨m,B⟩ := Circuit.reach (δ/α)
  obtain ⟨θ,t,u,H⟩ := walk a b h m e
  refine ⟨θ,t,u,?_⟩
  intro c x y z w q L S p G J U V r k l D
  refine (H p G J U V (B r k l (by positivity) ?_) l D).2
  intro i o
  rw [mem_closedBall,← mul_assoc,div_mul_cancel₀ _ a.ne']
  linarith only [U i o,U z k,dist_triangle_right i z x,dist_nonneg (x:=z) (y:=x)]

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
