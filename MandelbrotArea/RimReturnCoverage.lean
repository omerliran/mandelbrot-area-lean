module

public import MandelbrotArea.RimReturnCascade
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
# Coverage criteria from simultaneous passages and parameter motion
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

/-- Persistent simultaneous obstructions, allowing any fixed
multiplicative separation along the moving preimages. -/
@[expose] public def PersistentPairs (c : ℂ) :=
  ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (N : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
    ∃ n z, 0 < n ∧ ‖z‖ < δ ∧ Slow c z n A B ∧ Both c z n N ε

public theorem failure_cases (s : InfiniteReturns c) (h : ¬Ample c) :
    PersistentPairs c ∨ Missing c := by
  by_cases y : Missing c
  · exact .inr y
  unfold Missing at y
  obtain ⟨A,B,p,k,d⟩ := not_not.mp y
  refine .inl ⟨A,B,p,k,?_⟩
  intro N ε δ t u
  obtain ⟨r,b,e⟩ := for_preimages s h p k N t
  obtain ⟨n,f,z,j,w⟩ := d (min δ r) (lt_min u b)
  exact ⟨n,z,f,(lt_min_iff.mp j).1,w,e f (lt_min_iff.mp j).2 w⟩

/-- A violation on any sequence of small levels suffices, provided the
two parameter-space obstructions are excluded simultaneously. -/
public theorem coverage_of_level_gap (s : InfiniteReturns c) (h : ¬PersistentPairs c)
    (t : 1 < A) (u : A < B) (C : ℝ) (p : 0 < ε)
    (e : ∀ δ : ℝ, 0 < δ → ∃ n U V R, Level c (n+1) U V ∧
      IsGreatest (norm '' filled ((quad c)^[n+1]) U) R ∧ R < δ ∧
      ∀ i > 0, ¬Crossing c (filled ((quad c)^[n+1]) U) (n+1) i R A B C ε) :
    Ample c := by
  by_contra k
  have m := (failure_cases s k).resolve_left h
  obtain ⟨δ,w,b⟩ := m.level_trace s t u C p
  obtain ⟨n,U,V,R,l,g,d,z⟩ := e δ w
  obtain ⟨i,v,y⟩ := b l g d
  exact z i v y

public theorem coverage_of_trace_gap (s : InfiniteReturns c) (h : ¬PersistentPairs c)
    (t : 1 < A) (u : A < B) (C : ℝ) (p : 0 < ε) (k : 0 < κ) (N : ℕ)
    (e : ∀ δ : ℝ, 0 < δ → ∃ R m S, 0 < R ∧ R < δ ∧ Wide c R κ m S ∧
      ¬Cascade c S A B C ε N m R) : Ample c := by
  by_contra g
  have m := (failure_cases s g).resolve_left h
  obtain ⟨δ,w,b⟩ := m.cascade s t u C p k N
  obtain ⟨R,n,S,l,f,y,z⟩ := e δ w
  obtain ⟨x,j,r⟩ := y.2.2.2
  exact z (b l f y.1 (y.2.2.1.mono_right ball_subset_closedBall) y.2.1
    (fun D ↦ r.not_ge (D x j c y.2.1).le))

public theorem coverage_of_ratio (s : InfiniteReturns c) (h : ¬PersistentPairs c)
    (t : 1 < B) (p : 0 < K)
    (e : ∀ δ : ℝ, 0 < δ → ∃ k q, k < q ∧ size c q < δ ∧ size c k ≤ B*size c q ∧
      (∀ j, k < j → j < q → B*size c q ≤ size c j) ∧
      ‖dyn c q‖ / ‖dyn c k‖ ≤ K) : Ample c := by
  by_contra g
  have m := (failure_cases s g).resolve_left h
  obtain ⟨δ,w,b⟩ := m.ratio s t (show 0 < K+1 by positivity)
  obtain ⟨k,q,l,f,y,z,v⟩ := e δ w
  linarith only [b l f y z,v]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
