module

public import MandelbrotArea.RimReturnGapRigidColor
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
# A return disk marked by an actual point of the critical orbit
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

public structure Patch (c : ℂ) (k q : ℕ) (x : ℂ) (L κ α θ : ℝ) : Prop where
  label : Label c k L κ q
  point : ∃ i m, q = i-m ∧ x = critical m c ∧ i ≤ k+1 ∧
    Drop c i m 1 ∧ ‖dyn c i‖ ≤ θ
  inverse : Backward.Inverse c ((quad c)^[q] x) x q (16*α*L^2)
  moves : dist ((quad c)^[q] x) x ≤ θ*L^2

public lemma Patch.mono (h : Patch c k q x L κ α θ) (e : θ ≤ ε) :
    Patch c k q x L κ α ε := by
  obtain ⟨i,m,p,t,y,b,u⟩ := h.point
  exact ⟨h.label,⟨_,_,p,t,y,b,u.trans e⟩,h.inverse,
    h.moves.trans (mul_le_mul_of_nonneg_right e (sq_nonneg _))⟩

public lemma Patch.bound (h : Patch c k q x L κ α θ) (s : InfiniteReturns c) :
    ‖mulAt c x q‖ ≤ 2 := by
  obtain ⟨i,m,rfl,rfl,_,b,_⟩ := h.point
  have G := b.gain
  rw [chain_rule b.short.le,norm_mul] at G
  exact le_of_mul_le_mul_right G (norm_pos_iff.mpr (no_short s _).nonzero)

public lemma Patch.range (h : Patch c k q x L κ α θ) (s : InfiniteReturns c)
    (p : 0 < L) (a : 0 < α) (v : z ∈ closedBall x (α*L^2)) :
    dist ((quad c)^[q] z) ((quad c)^[q] x) < 16*α*L^2 ∧
      ∀ i < q, (quad c)^[i] z ≠ 0 := by
  apply Rotor.range h.inverse (h.bound s)
  linarith only [mem_closedBall.mp v,mul_pos a (sq_pos_of_pos p)]

public lemma Patch.window (h : Patch c k q x L κ α θ) (s : InfiniteReturns c)
    (p : 0 < L) (a : 0 < α) (b : 16*α ≤ 1)
    (e : θ ≤ 1) (v : z ∈ closedBall x (α*L^2)) :
    dist ((quad c)^[q] z) z ≤ 4*L^2 := by
  linarith only [dist_triangle ((quad c)^[q] z) ((quad c)^[q] x) z,
    dist_triangle_right ((quad c)^[q] x) z x,(h.range s p a v).1,h.moves,
    mem_closedBall.mp v,mul_le_mul_of_nonneg_right b (sq_nonneg L),
    mul_le_mul_of_nonneg_right e (sq_nonneg L),sq_nonneg L]

@[expose] public def NearFix (c : ℂ) (k : ℕ) (L κ α θ ξ : ℝ) :=
  ∃ q x, Patch c k q x L κ α θ ∧ |dist x c - ξ| ≤ θ*L^2

@[expose] public def Stationary (c : ℂ) (k : ℕ) (L κ T α ε : ℝ) :=
  ∃ q x, Patch c k q x L κ (32*α) ε ∧ dist x c ≤ (2*T^2+1)*L^2 ∧
    ∀ z ∈ closedBall x (α*L^2), dist ((quad c)^[q] z) z ≤ ε*L^2

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
