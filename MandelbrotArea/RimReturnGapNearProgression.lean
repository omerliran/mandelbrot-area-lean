module

public import MandelbrotArea.RimReturnGapNearAdditional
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
# One shift for the centers at almost all comparable times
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

public theorem progression (w : 1 ≤ B) (t : 1 ≤ T) (e : 0 < δ) (u : ℕ) :
    ∃ N : ℕ, ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B → u ≤ k →
      ∃ j : ℕ, 0 < j ∧ (u+1)*j ≤ k+1 ∧ ∃ V : Finset ℕ, V.card ≤ N ∧
        (∀ i ∈ V, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) ∧
        ∀ i ≤ k, ‖critical i c‖ ≤ T*‖critical k c‖ → i ∉ V → Advances c j i δ := by
  obtain ⟨β,p,_,H⟩ := Extension.base w
  obtain ⟨α,o,l,G⟩ := shift e p
  obtain ⟨N,F⟩ := most w t o (show 1 ≤ T^2+1 by linarith only [sq_nonneg T]) u
  refine ⟨N,?_⟩
  intro c k s h x
  let I := (Finset.range (k+1)).filter (fun i ↦ ‖critical i c‖ ≤ T*‖critical k c‖)
  have Y (i) : i ∈ I ↔ i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ := by
    simp only [I,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  by_cases r : N < I.card
  · obtain ⟨j,J,K,V,Q,W,U⟩ := F s h r (fun i ↦ (Y i).mp)
    refine ⟨j,J,K,V,W,fun i z ↦ (Y i).mp (Q z),?_⟩
    intro i a d M
    have D := H s.exceptional_mem.2 h
    have P := norm_pos_iff.mpr (LocalSize.no_zero s.exceptional_mem.2 k)
    have S := U i ((Y i).mpr ⟨a,d⟩) M
    have C : dist (critical (i+1) c) c ≤ T^2*‖critical k c‖^2 := by
      rw [square_distance,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) d 2
    have A : ball (critical (i+1) c) (α*‖critical k c‖^2) ⊆
        closedBall c ((T^2+1)*‖critical k c‖^2) := by
      intro z b
      rw [mem_closedBall]
      linarith only [C,mem_ball.mp b,dist_triangle z (critical (i+1) c) c,
        mul_le_mul_of_nonneg_right l (sq_nonneg ‖critical k c‖)]
    exact advances s.exceptional_mem.2 (fun _ y v _ m ↦ G P J (D.earlier _ a)
      (mem_closedBall_self (by positivity)) A S m y v)
  exact ⟨1,one_pos,by omega,I,le_of_not_gt r,fun i ↦ (Y i).mp,fun i a d m ↦
    (m ((Y i).mpr ⟨a,d⟩)).elim⟩

public theorem progression_gain (s : InfiniteReturns c) (f : ¬Ample c)
    (w : 1 ≤ B) (t : 1 ≤ T) (e : 0 < δ) (d : 0 < ε) (u : ℕ) :
    ∀ᶠ k in atTop, Shielded c k B →
      ∃ j : ℕ, 0 < j ∧ (u+1)*j ≤ k+1 ∧ ∃ V : Finset ℕ,
        (∑ i ∈ V, Contacts.gain c i) < ε ∧
        ∀ i ≤ k, ‖critical i c‖ ≤ T*‖critical k c‖ → i ∉ V → Advances c j i δ := by
  obtain ⟨N,F⟩ := progression w t e u
  filter_upwards [bounded s f w t d N,eventually_ge_atTop u] with k G h S
  obtain ⟨j,p,v,V,Q,W,U⟩ := F s S h
  exact ⟨j,p,v,V,G S V Q W,U⟩

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
