module

public import MandelbrotArea.RimReturnGapNearSame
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
# Covering for all but boundedly many visits and all but small total gain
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

/-- The number of exceptions to simultaneous covering is uniformly
bounded. This statement has no assumption on gains. -/
public theorem most (w : 1 ≤ B) (t : 1 ≤ T) (a : 0 < α) (b : 1 ≤ A) (u : ℕ) :
    ∃ N : ℕ, ∀ {c : ℂ} {k : ℕ} {I : Finset ℕ},
      InfiniteReturns c → Shielded c k B → N < I.card →
      (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) →
      ∃ j : ℕ, 0 < j ∧ (u+1)*j ≤ k+1 ∧
        ∃ V : Finset ℕ, V ⊆ I ∧ V.card ≤ N ∧
          ∀ i ∈ I, i ∉ V → closedBall c (A*‖critical k c‖^2) ⊆
            ((quad c)^[j]) '' ball (critical (i+1) c) (α*‖critical k c‖^2) := by
  obtain ⟨θ,o,F⟩ := simultaneous w t a b u
  obtain ⟨N,G⟩ := Sweep.count w t o
  refine ⟨N,?_⟩
  intro c k I s h n Y
  let V := I.filter (fun i ↦ θ ≤ ‖dyn c (i+1)‖)
  have W : V.card ≤ N := by
    apply G s h
    intro i x
    obtain ⟨l,e⟩ := Finset.mem_filter.mp x
    exact ⟨(Y i l).1,(Y i l).2,e⟩
  have L : (I \ V).Nonempty := Finset.sdiff_nonempty.mpr
    (fun r ↦ n.not_ge ((Finset.card_le_card r).trans W))
  obtain ⟨j,p,v,Q⟩ := F s h L (by
    intro i x
    obtain ⟨l,e⟩ := Finset.mem_sdiff.mp x
    exact ⟨(Y i l).1,(Y i l).2,le_of_not_ge (fun a ↦ e (Finset.mem_filter.mpr ⟨l,a⟩))⟩)
  exact ⟨j,p,v,V,Finset.filter_subset _ _,W,fun i l e ↦ Q _ (Finset.mem_sdiff.mpr ⟨l,e⟩)⟩

public theorem gain_cover (s : InfiniteReturns c) (f : ¬Ample c) (w : 1 ≤ B) (t : 1 ≤ T)
    (a : 0 < α) (b : 1 ≤ A) (u : ℕ) (d : 0 < δ) :
    ∀ᶠ k in atTop, Shielded c k B →
      ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) →
      δ ≤ ∑ i ∈ I, Contacts.gain c i →
      ∃ j : ℕ, 0 < j ∧ (u+1)*j ≤ k+1 ∧
        ∃ V : Finset ℕ, V ⊆ I ∧ (∑ i ∈ V, Contacts.gain c i) < δ ∧
          ∀ i ∈ I, i ∉ V → closedBall c (A*‖critical k c‖^2) ⊆
            ((quad c)^[j]) '' ball (critical (i+1) c) (α*‖critical k c‖^2) := by
  obtain ⟨N,F⟩ := most w t a b u
  filter_upwards [bounded s f w t d N] with k W h I U X
  have l : N < I.card := lt_of_not_ge (fun m ↦ X.not_gt (W h I m U))
  obtain ⟨j,p,v,V,m,L,G⟩ := F s h l U
  exact ⟨j,p,v,V,m,W h V L (fun i e ↦ U _ (m e)),G⟩

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
