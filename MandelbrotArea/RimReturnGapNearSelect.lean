module

public import MandelbrotArea.RimReturnGapNearRecord
public import MandelbrotArea.RimReturnGapRotorModel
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
# Localizing a near-neutral return with an inverse of prescribed accuracy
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

public theorem step (t : 1 ≤ T) (p : 0 < κ) (w : 32768*κ ≤ 1)
    (v : 1024*κ*(T+1) ≤ 1) (a : 0 < d) (j₀ : d ≤ 1)
    (r : 0 < ε) (u : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c x : ℂ} {k j : ℕ} {L : ℝ}, Base c k L →
        InfiniteReturns c → j ≤ k+1 → AtPoint c x j L θ → dist x c ≤ T*L^2 →
        (∃ i ≤ j, ∃ m, Balanced c k i m L (T+1) κ ε (d/128) ∧
          dist (critical m c) x ≤ ε*L^2) ∨
        ∃ b ≤ j, Label c k L κ b ∧ ∃ l < b, AtPoint c x l L d := by
  obtain ⟨β,b,g,y⟩ := small_increase r
  let δ := min ε (min d (β^2*(d/128)))
  have D : 0 < δ := by unfold δ;positivity
  have V : δ ≤ ε := min_le_left _ _
  have C : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have Y : δ ≤ β^2*(d/128) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨θ,o,F⟩ := record t r u D (V.trans u)
  refine ⟨min θ 1,lt_min o one_pos,min_le_right _ _,?_⟩
  intro c x k j L H S J W Z
  have P := H.pos
  have N : AtPoint c x j L θ :=
    ⟨W.1.trans (min_le_left _ _),W.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))⟩
  obtain ⟨i,l,A,X,m,Q,U,E⟩ := F S P N Z
  have I := l.trans J
  have M : dist (critical i c) c ≤ (T+1)*L^2 := by
    linarith only [dist_triangle (critical i c) x c,X,Z,
      mul_le_mul_of_nonneg_right (C.trans j₀) (sq_nonneg L),sq_nonneg L]
  have K := Base.label Q H S I (A.trans (C.trans j₀)) M p w v
  by_cases h : Backward.Inverse c (critical i c) (critical m c) (i-m) ((d/128)*L^2)
  · have B : dist (critical m c) (critical i c) ≤ β^2*((d/128)*L^2) := by
      rw [← mul_assoc]
      exact E.trans (mul_le_mul_of_nonneg_right Y (sq_nonneg _))
    exact Or.inl ⟨i,l,m,⟨Q.pos,Q.short,I,K,M,by linarith only [A,V,D],Q.move,Q.ratio,
      (inverse_ratio (no_short S _) h Q.short b g B).trans (mul_le_mul_of_nonneg_right y
        (norm_nonneg _)),h⟩,U.trans (mul_le_mul_of_nonneg_right V (sq_nonneg _))⟩
  obtain ⟨a,o,G,R⟩ := H.blocked (by positivity) I Q.pos Q.short h
  refine Or.inr ⟨i-m,by omega,K,a,o,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < L^2 by positivity)
    linarith only [R,mul_pos (show 0 < d by assumption) (sq_pos_of_pos P)]
  linarith only [G,X,dist_triangle (critical a c) (critical i c) x,
    mul_le_mul_of_nonneg_right C (sq_nonneg L),mul_pos (show 0 < d by assumption) (sq_pos_of_pos P)]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
