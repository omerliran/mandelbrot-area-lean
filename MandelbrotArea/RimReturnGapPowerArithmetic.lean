module

public import MandelbrotArea.RimReturnGapBranchesMatched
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
# Cubic time estimates with room for a spatial error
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

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

namespace Power
variable {u₀ b₁ γ : ℝ}

public lemma shape (p : 0 < β) (u : β ≤ 13/25) :
    (1-β)^3*(1+β)^2*(99-400*β^3+400*β^2) ≤ (1-β/100)*(99-400*β^3) := by
  let x := 13/25-β
  have b : 0 ≤ x := sub_nonneg.mpr u
  have e : (1-β/100)*(99-400*β^3) - (1-β)^3*(1+β)^2*(99-400*β^3+400*β^2) =
      (186553858425*β^8 + 5309240766875*β^7*x + 23732830390625*β^6*x^2 +
       47303525484375*β^5*x^3 + 52996568359375*β^4*x^4 + 36196064453125*β^3*x^5 +
       14185302734375*β^2*x^6 + 2392822265625*β*x^7)/250994068 := by
    unfold x
    ring
  rw [← sub_nonneg,e]
  positivity

public lemma fraction (a : 0 < A) (u : β ≤ 1) (b : D ≤ 8*A*(1+β/1000))
    (f : (1-β/1000)*A ≤ (1-β)^3*D) : β ≤ 13/25 := by
  by_contra! h
  have g := pow_le_pow_left₀ (sub_nonneg.mpr u)
    (show 1-β ≤ 1-13/25 by linarith only [h]) 3
  have e : D ≤ 8*A*(1+1/1000) := by linarith only [b,mul_le_mul_of_nonneg_left u a.le]
  linarith only [f,a,mul_le_mul_of_nonneg_right g
    (show 0 ≤ 8*A*(1+1/1000) by positivity),mul_le_mul_of_nonneg_right e
    (show 0 ≤ (1-β)^3 from pow_nonneg (sub_nonneg.mpr u) 3),mul_le_mul_of_nonneg_left u a.le]

public lemma impossible (p : 0 < β) (u : β ≤ 13/25) (a : 0 < A) (o : 0 < r)
    (x : 400*β^3*R = (99-400*β^3)*r)
    (y : (1-β/1000)*A ≤ (1-β)^3*D)
    (h : β*R*D ≤ (1+β)^2*(r+β*R)*(A*(1+β/1000))) : False := by
  have t : 0 < 99-400*β^3 := by linarith only [pow_le_pow_left₀ p.le u 3]
  have g := mul_le_mul_of_nonneg_left h (show 0 ≤ 400*β^2*(1-β)^3 by
    have : 0 ≤ 1-β := by linarith only [u]
    positivity)
  have z := mul_le_mul_of_nonneg_right (shape p u) (show 0 ≤ r*(A*(1+β/1000)) by positivity)
  have X : 400*β^3*R*D = (99-400*β^3)*r*D := congrArg (fun s : ℝ ↦ s*D) x
  have Y : 400*β^3*R*(1+β)^2*(1-β)^3*(A*(1+β/1000)) =
      (99-400*β^3)*r*(1+β)^2*(1-β)^3*(A*(1+β/1000)) :=
    congrArg (fun s : ℝ ↦ s*(1+β)^2*(1-β)^3*(A*(1+β/1000))) x
  have J : (1-β/100)*(1+β/1000) < 1-β/1000 := by linarith only [p,sq_nonneg β]
  linarith only [g,z,Y,congrArg (fun s : ℝ ↦ s*(1-β)^3) X,
    mul_le_mul_of_nonneg_right y (mul_pos t o).le,
    mul_lt_mul_of_pos_right J (mul_pos a (mul_pos t o))]

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
