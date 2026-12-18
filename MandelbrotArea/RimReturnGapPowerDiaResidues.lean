module

public import MandelbrotArea.RimReturnGapPowerDiaLabel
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
# Uniform congruences at close and opposite pairs of critical values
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

namespace Diameter
open Contact
variable {N : ℕ}

open Envelope

public theorem residues (s : InfiniteReturns c) (h : Level c p U V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j : ℕ,
      (dist (critical i c) (critical j c) ≤ ε*‖critical j c‖ →
        (i+1)%p = (j+1)%p) ∧
      (dist (critical i c) (-critical j c) ≤ ε*‖critical j c‖ →
        p ∣ i+1 ∧ p ∣ j+1) := by
  have H : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p,
      ∀ x ∈ orbitSet c ∩ tile c p U i, ∀ y ∈ orbitSet c ∩ tile c p U j,
      (dist x y < r → i = j) ∧ (dist x (-y) < r → i = 0 ∧ j = 0) := by
    apply (Finset.eventually_all _).mpr
    intro i a
    apply (Finset.eventually_all _).mpr
    intro j b
    exact separated s h (Finset.mem_range.mp a) (Finset.mem_range.mp b)
  obtain ⟨r,b,u⟩ := (H.and self_mem_nhdsWithin).exists
  have A : 0 < r := u
  have P (i) : critical i c ∈ orbitSet c ∩ tile c p U ((i+1)%p) := by
    refine ⟨subset_closure ⟨i+1,zero_start c i⟩,?_⟩
    have T := h.visit (i+1)
    rwa [zero_start] at T
  refine ⟨r/4,by positivity,?_⟩
  intro i j
  obtain ⟨M,N⟩ := b _ (Finset.mem_range.mpr (Nat.mod_lt _ h.pos))
    _ (Finset.mem_range.mpr (Nat.mod_lt _ h.pos)) _ (P i) _ (P j)
  have e : r/4*‖critical j c‖ < r := by
    linarith only [A,mul_le_mul_of_nonneg_left (critical_bound s.exceptional_mem.1 j) A.le]
  refine ⟨fun y ↦ M (y.trans_lt e),?_⟩
  intro y
  obtain ⟨a,q⟩ := N (y.trans_lt e)
  exact ⟨Nat.dvd_of_mod_eq_zero a,Nat.dvd_of_mod_eq_zero q⟩

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
