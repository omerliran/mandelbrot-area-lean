module

public import MandelbrotArea.RimReturnGapFactorMarked
public import MandelbrotArea.LandingFailure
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
# Absolute derivative bounds for every comparison factor greater than one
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

namespace Factor
open Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

/-- The factor B may be chosen arbitrarily close to one. The derivative
bound may depend on B and on the chart parameter, but is uniform over
the complex parameter and every such guide. -/
public theorem guided (p : 0 < η) (q : η < 1) (a : 1 < B) :
    ∃ A T : ℝ, 0 < A ∧ 1 ≤ T ∧ ∀ {c : ℂ} {n k : ℕ} {L : ℝ},
      InfiniteReturns c → Guided c n k L η →
      ∃ q z, 0 < q ∧ q ≤ k+1 ∧ L ≤ 2*‖z‖ ∧ ‖z‖ ≤ T*L ∧ Slow c z q A B := by
  obtain ⟨T,t,G⟩ := marked p q
  obtain ⟨A,v,F⟩ := select t a
  refine ⟨A,T,v,t,?_⟩
  intro c n k L s h
  obtain ⟨y,Y⟩ := G s h
  exact F s h Y

public theorem uniform (a : 1 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ c : ℂ, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ n : ℕ, 0 < n ∧ ∃ z, ‖z‖ < δ ∧ Slow c z n A B := by
  obtain ⟨_,η,_,p,q,Y⟩ := guided_samples
  obtain ⟨A,T,v,t,F⟩ := guided p q a
  refine ⟨A,v,?_⟩
  intro c s δ d
  have w := one_pos.trans_le t
  obtain ⟨k,l,n,L,_,h⟩ := (Y c s (δ/T) (by positivity)).exists
  obtain ⟨n,z,r,_,_,o,Z⟩ := F s h
  exact ⟨n,r,z,o.trans_lt ((lt_div_iff₀' w).mp ((h.earlier _ le_rfl).trans_lt l)),Z⟩

public theorem twelve : ∃ A : ℝ, 0 < A ∧ ∀ c : ℂ, InfiniteReturns c → Supply c A :=
  uniform (by norm_num : (1:ℝ)<12)

public theorem synchronized : ∃ A : ℝ, 0 < A ∧
    ∀ c : ℂ, InfiniteReturns c → ¬Ample c → Synchronized c A := by
  obtain ⟨A,p,F⟩ := twelve
  exact ⟨A,p,fun c s h ↦ (F c s).synchronized s h p⟩

end Factor

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
