module

public import MandelbrotArea.RimReturnGapNearFiber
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
# Keeping the original weak visits during a descent in return times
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

/-- The target remains the original orbit point throughout descent.
The witness and its time are allowed to change. -/
@[expose] public def Ready (c : ℂ) (k b l : ℕ) (L T κ θ : ℝ) (n : ℕ) : Prop :=
  dist (critical (n+1) c) c ≤ T*L^2 ∧
    ∃ j ≤ n+1, j ≤ k+1 ∧ b*j ≤ n+1 ∧
      High c k L κ l j ∧ AtPoint c (critical (n+1) c) j L θ

/-- A periodic point with a short return time. Optionally, a guided
sample controls the complex argument of the multiplier. -/
@[expose] public def Match (c : ℂ) (k b : ℕ) (L κ η ε : ℝ) (n : ℕ) (y : ℕ × ℂ) : Prop :=
  Label c k L κ y.1 ∧ y.1 ≤ n ∧ b*y.1 ≤ n+1 ∧ Cycle c y.2 y.1 ε ∧
    dist y.2 (critical (n+1) c) < ε*L^2 ∧
    ∀ m, Guided c m k L η → dist (mulAt c y.2 y.1) 1 < ε

/-- The same integer controlling gain loss controls the reciprocal size
of a disk of bounded displacement for the periodic point. -/
@[expose] public def Marked (c : ℂ) (k : ℕ) (L T κ : ℝ) (m : ℕ) (y : ℕ × ℂ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 1 ≤ (m:ℝ)*σ ∧ Tracked c k L (T+2) κ σ y

public theorem Marked.mono {y : ℕ × ℂ} (h : Marked c k L T κ m y) (u : m ≤ n) :
    Marked c k L T κ n y := by
  obtain ⟨σ,a,b,v,W⟩ := h
  exact ⟨σ,a,b,v.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast u) a.le),W⟩

public theorem marked_layer (η : ℝ) (t : 1 ≤ T) (p : 0 < κ) (w : 32768*κ ≤ 1)
    (v : 1024*κ*(T+1) ≤ 1) (a : 0 < d) (j₀ : d ≤ 1) :
    ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {k b l : ℕ} {L : ℝ} {I : Finset ℕ} {g : ℕ → ℝ},
      Base c k L → InfiniteReturns c →
      (∀ i ∈ I, Ready c k b l L T κ θ i ∧ ¬Ready c k b (l+1) L T κ d i) →
      (∀ i ∈ I, 0 ≤ g i) → 0 < ∑ i ∈ I, g i →
      ∃ y : ℕ × ℂ, ∃ V : Finset ℕ, V ⊆ I ∧ V.Nonempty ∧
        (∑ i ∈ I, g i) ≤ ((J:ℝ)+1)*(∑ i ∈ V, g i) ∧
        Marked c k L T κ (J+1) y ∧ ∀ i ∈ V, Match c k b L κ η ε i y := by
  obtain ⟨J,K⟩ := count (show 1 ≤ T+2 by linarith only [t]) p (by linarith only [w])
    (show 0 < d/128/16 by positivity) (by linarith only [j₀])
  obtain ⟨N,h⟩ := exists_nat_gt (1/(d/128/16))
  refine ⟨J+N,?_⟩
  intro ε e
  obtain ⟨δ,r,u,F⟩ := track η t (show 0 < d/128 by positivity)
    (by linarith only [j₀]) e
  obtain ⟨θ,o,A,G⟩ := step t p w v a j₀ r u
  refine ⟨θ,o,A,?_⟩
  intro c k b l L I g B s H q f
  let P := fun i y ↦ Tracked c k L (T+2) κ (d/128/16) y ∧ Match c k b L κ η ε i y
  have U (n) (x : n ∈ I) : ∃ y, P n y := by
    obtain ⟨⟨z,j,O,X,Z,W,Y⟩,V⟩ := H _ x
    rcases G B s X Y z with ⟨i,h,m,D,M⟩|⟨r,R,E,i,u,Q⟩
    · obtain ⟨w,J,C⟩ := F B s z D M
      have L₀ := D.start
      have L₁ := D.stop
      exact ⟨(i-m,w),J,D.label,by dsimp;omega,
        (Nat.mul_le_mul_left b ((Nat.sub_le _ _).trans h)).trans Z,C⟩
    exact (V ⟨z,i,by omega,by omega,(Nat.mul_le_mul_left b (u.le.trans R)).trans Z,
      (W.mono R).insert E u,Q⟩).elim
  have D (V : Finset (ℕ × ℂ)) (m : ∀ y ∈ V, ∃ i ∈ I, P i y) : V.card ≤ J := by
    apply K B s
    intro y j
    obtain ⟨_,_,R,_⟩ := m _ j
    exact R
  obtain ⟨y,V,U,Q,G,W⟩ := fiber U D q f
  refine ⟨y,V,U,Q,G.trans ?_,?_,fun i a ↦ (W i a).2⟩
  · apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun i h ↦ q i (U h)))
    exact add_le_add_left (by exact_mod_cast Nat.le_add_right J N) 1
  obtain ⟨i,f⟩ := Q
  refine ⟨d/128/16,by positivity,by linarith only [j₀],?_,(W i f).1⟩
  have z := (div_lt_iff₀ (by positivity)).mp h
  exact z.le.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show N ≤ J+N+1 by omega)) (by positivity))

public theorem layer (η : ℝ) (t : 1 ≤ T) (p : 0 < κ) (w : 32768*κ ≤ 1)
    (v : 1024*κ*(T+1) ≤ 1) (a : 0 < d) (j₀ : d ≤ 1) :
    ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {k b l : ℕ} {L : ℝ} {I : Finset ℕ} {g : ℕ → ℝ},
      Base c k L → InfiniteReturns c →
      (∀ i ∈ I, Ready c k b l L T κ θ i ∧ ¬Ready c k b (l+1) L T κ d i) →
      (∀ i ∈ I, 0 ≤ g i) → 0 < ∑ i ∈ I, g i →
      ∃ y : ℕ × ℂ, ∃ V : Finset ℕ, V ⊆ I ∧ V.Nonempty ∧
        (∑ i ∈ I, g i) ≤ ((J:ℝ)+1)*(∑ i ∈ V, g i) ∧ ∀ i ∈ V, Match c k b L κ η ε i y := by
  obtain ⟨J,H⟩ := marked_layer η t p w v a j₀
  refine ⟨J,fun ε e ↦ ?_⟩
  obtain ⟨θ,h,l,F⟩ := H ε e
  refine ⟨θ,h,l,?_⟩
  intro c k b l L I g B s m q f
  obtain ⟨y,V,U,Q,G,_,W⟩ := F B s m q f
  exact ⟨y,V,U,Q,G,W⟩

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
