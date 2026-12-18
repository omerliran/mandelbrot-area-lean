module

public import MandelbrotArea.RimReturnLevel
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
# Ordered passages through arbitrarily many radial intervals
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

/-- Read from the terminal disk backwards, with the reference radius
multiplied by B after each passage. -/
@[expose] public def Cascade (c : ℂ) (S : Set ℂ) (A B C ε : ℝ) : ℕ → ℕ → ℝ → Prop
  | 0, _, _ => True
  | N+1, m, R => ∃ j, Crossing c S m j R A B C ε ∧ Cascade c S A B C ε N j (B*R)

/-- The number of intervals, their relative thickness, and the allowed
relative diameters may all be prescribed before the scale is chosen. -/
public theorem Missing.cascade (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) (C : ℝ) (p : 0 < ε) (k : 0 < κ) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R m S}, 0 < R → R < δ → IsPreconnected S →
      MapsTo ((quad c)^[m]) S (closedBall 0 R) → c ∈ S → ¬Narrow S (κ*R^2) →
      Cascade c S A B C ε N m R := by
  induction N generalizing κ with
  | zero => exact ⟨1,one_pos,fun _ _ _ _ _ _ ↦ trivial⟩
  | succ N ih =>
    have b := zero_lt_one.trans (t.trans u)
    obtain ⟨δ,z,h⟩ := a.synchronized s t u k C p
    obtain ⟨γ,v,g⟩ := ih (show 0 < κ/B^2 by positivity)
    refine ⟨min δ (γ/B),lt_min z (by positivity),?_⟩
    intro R m S o d e y l w
    obtain ⟨j,Q⟩ := h o (lt_min_iff.mp d).1 e y l w
    have i : B*R < γ := by rw [mul_comm];exact (lt_div_iff₀ b).mp (lt_min_iff.mp d).2
    refine ⟨j,Q,g (by positivity) i e ?_ l ?_⟩
    · exact fun x m ↦ mem_closedBall_zero_iff.mpr (Q.2.1 x m).2.le
    rw [show κ/B^2 * (B*R)^2 = κ*R^2 by field_simp]
    exact w

public theorem Cascade.times (y : Cascade c S A B C ε n m R) :
    ∃ q : ℕ → ℕ, ∀ i < n, q i < m ∧ (∀ j < i, q i < q j) ∧
      (∀ x ∈ S, A*(B^i*R) < ‖(quad c)^[q i] x‖ ∧ ‖(quad c)^[q i] x‖ < B*(B^i*R)) ∧
      Narrow ((quad c)^[q i] '' S) (ε*(B^i*R)) := by
  induction n generalizing m R with
  | zero => exact ⟨fun _ ↦ 0,fun _ h ↦ by omega⟩
  | succ n ih =>
    obtain ⟨j,w,z⟩ := y
    obtain ⟨q,l⟩ := ih z
    let F := fun i : ℕ ↦ Nat.casesOn (motive:=fun _ ↦ ℕ) i j q
    refine ⟨F,?_⟩
    rintro (_|i) h
    · simp only [pow_zero,one_mul]
      exact ⟨w.1,fun _ b ↦ by omega,w.2.1,w.2.2.1⟩
    rw [pow_succ,mul_assoc (B^i) B R]
    obtain ⟨p,t,u,v⟩ := l i (by omega)
    refine ⟨p.trans w.1,?_,u,v⟩
    rintro (_|k) E
    · exact p
    exact t k (by omega)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
