module

public import MandelbrotArea.RimReturnGapNearLayer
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
# A weighted choice of one actual periodic point with accuracy set by its share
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

public theorem marked_sift (η : ℝ) (t : 1 ≤ T) (p : 0 < κ) (w : 32768*κ ≤ 1)
    (v : 1024*κ*(T+1) ≤ 1) {e : ℕ → ℝ} (u : ∀ n, 0 < e n) :
    ∃ θ : ℝ, ∃ M : ℕ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {k b : ℕ} {L : ℝ} {I : Finset ℕ} {g : ℕ → ℝ},
      Base c k L → InfiniteReturns c →
      (∀ i ∈ I, Ready c k b 0 L T κ θ i) →
      (∀ i ∈ I, 0 ≤ g i) → 0 < ∑ i ∈ I, g i →
      ∃ m ≤ M, 0 < m ∧ ∃ y : ℕ × ℂ, ∃ V : Finset ℕ, V ⊆ I ∧ V.Nonempty ∧
        (∑ i ∈ I, g i) ≤ (m:ℝ)*(∑ i ∈ V, g i) ∧
          Marked c k L T κ m y ∧ ∀ i ∈ V, Match c k b L κ η (e m) i y := by
  classical
  obtain ⟨N,F⟩ := Base.label_ceiling p (by linarith only [w])
  have Y (n l : ℕ) (h : N ≤ n+l) {e : ℕ → ℝ} (u : ∀ m, 0 < e m) :
      ∃ θ : ℝ, ∃ M : ℕ, 0 < θ ∧ θ ≤ 1 ∧
        ∀ {c : ℂ} {k b : ℕ} {L : ℝ} {I : Finset ℕ} {g : ℕ → ℝ},
        Base c k L → InfiniteReturns c →
        (∀ i ∈ I, Ready c k b l L T κ θ i) →
        (∀ i ∈ I, 0 ≤ g i) → 0 < ∑ i ∈ I, g i →
        ∃ m ≤ M, 0 < m ∧ ∃ y : ℕ × ℂ, ∃ V : Finset ℕ, V ⊆ I ∧ V.Nonempty ∧
          (∑ i ∈ I, g i) ≤ (m:ℝ)*(∑ i ∈ V, g i) ∧
            Marked c k L T κ m y ∧ ∀ i ∈ V, Match c k b L κ η (e m) i y := by
    induction n generalizing l e with
    | zero =>
      refine ⟨1,0,one_pos,le_rfl,?_⟩
      intro c k b L I g B s m _ a
      have A : I.Nonempty := by
        by_contra! V
        rw [V,Finset.sum_empty] at a
        exact a.false
      obtain ⟨i,j⟩ := A
      obtain ⟨_,_,_,_,_,⟨V,J,H⟩,_⟩ := m i j
      have Z := F (I:=V) B s (fun q a ↦ (H _ a).2)
      omega
    | succ n ih =>
      obtain ⟨d,M,a,r,G⟩ := ih (l+1) (by omega) (e:=fun m ↦ e (2*m)) (fun m ↦ u _)
      obtain ⟨J,H⟩ := marked_layer η t p w v a r
      obtain ⟨θ,P,Q,E⟩ := H _ (u (2*(J+1)))
      refine ⟨θ,max (2*M) (2*(J+1)),P,Q,?_⟩
      intro c k b L I g B s m U O
      let A := Ready c k b (l+1) L T κ d
      have D := Finset.sum_filter_add_sum_filter_not I A g
      by_cases Y : (∑ i ∈ I, g i) ≤ 2*(∑ i ∈ I.filter A, g i)
      · obtain ⟨z,z₀,z₁,y,V,W,K,R,m₀,L₀⟩ := G (I:=I.filter A) (g:=g) B s
          (fun i a ↦ (Finset.mem_filter.mp a).2)
          (fun i a ↦ U i (Finset.mem_filter.mp a).1) (by linarith only [O,Y])
        refine ⟨2*z,by omega,by omega,y,V,W.trans (Finset.filter_subset _ _),K,?_,m₀.mono (by omega),L₀⟩
        push_cast
        linarith only [R,Y]
      obtain ⟨y,V,W,K,R,m₀,L₀⟩ := E (I:=I.filter (fun i ↦ ¬ A i)) (g:=g) B s
        (fun i a ↦ ⟨m _ (Finset.mem_filter.mp a).1,(Finset.mem_filter.mp a).2⟩)
        (fun i a ↦ U i (Finset.mem_filter.mp a).1) (by linarith only [O,Y,D])
      refine ⟨2*(J+1),le_max_right _ _,by omega,y,V,W.trans (Finset.filter_subset _ _),K,?_,m₀.mono (by omega),L₀⟩
      push_cast
      linarith only [R,Y,D]
  exact Y N 0 le_rfl u

public theorem sift (η : ℝ) (t : 1 ≤ T) (p : 0 < κ) (w : 32768*κ ≤ 1)
    (v : 1024*κ*(T+1) ≤ 1) {e : ℕ → ℝ} (u : ∀ n, 0 < e n) :
    ∃ θ : ℝ, ∃ M : ℕ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {k b : ℕ} {L : ℝ} {I : Finset ℕ} {g : ℕ → ℝ},
      Base c k L → InfiniteReturns c →
      (∀ i ∈ I, Ready c k b 0 L T κ θ i) →
      (∀ i ∈ I, 0 ≤ g i) → 0 < ∑ i ∈ I, g i →
      ∃ m ≤ M, 0 < m ∧ ∃ y : ℕ × ℂ, ∃ V : Finset ℕ, V ⊆ I ∧ V.Nonempty ∧
        (∑ i ∈ I, g i) ≤ (m:ℝ)*(∑ i ∈ V, g i) ∧
          ∀ i ∈ V, Match c k b L κ η (e m) i y := by
  obtain ⟨θ,M,h,a,E⟩ := marked_sift η t p w v u
  refine ⟨θ,M,h,a,?_⟩
  intro c k b L I g B s m q f
  obtain ⟨z,r,P,y,V,U,Q,G,_,W⟩ := E B s m q f
  exact ⟨z,r,P,y,V,U,Q,G,W⟩

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
