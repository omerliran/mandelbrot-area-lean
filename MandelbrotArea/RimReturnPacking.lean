module

public import MandelbrotArea.RimReturnMargin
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
# Radius losses along separated orbits with a variable margin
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

/-- A record of encounters on a separated backward orbit. The common
bound β is free to shrink with the scale. -/
@[expose] public def Budget (c : ℂ) (R β : ℝ) (n : ℕ) (B : ℝ) :=
  ∃ (I : Finset ℕ) (G : ℕ → ℂ → ℂ) (V : ℕ → ℂ),
    (∀ i ∈ I, i < n ∧ (∃ f, Chart c R i f (G i)) ∧
      Away c R i (G i 0) ∧ V i ∈ disk ∧ G i (V i) = c ∧ 1-‖V i‖ ≤ β^2) ∧
    (∑ i ∈ I, Univalent.Punctured.loss (V i)) = B

namespace Budget

public lemma zero (c : ℂ) (R β : ℝ) : Budget c R β 0 0 :=
  ⟨∅,fun _ _ ↦ 0,fun _ ↦ 0,fun _ h ↦ (Finset.notMem_empty _ h).elim,Finset.sum_empty⟩

public lemma skip (h : Budget c R β i B) : Budget c R β (i+1) B := by
  obtain ⟨I,G,V,t,e⟩ := h
  exact ⟨I,G,V,fun j l ↦ ⟨Nat.lt_succ_of_lt (t j l).1,(t j l).2⟩,e⟩

public lemma add (h : Budget c R β i B) (d : Chart c R i f g)
    (z : Away c R i (g 0)) (u : v ∈ disk) (r : g v = c) (b : 1-‖v‖ ≤ β^2) :
    Budget c R β (i+1) (B + Univalent.Punctured.loss v) := by
  obtain ⟨I,G,V,t,e⟩ := h
  have a : i ∉ I := fun u ↦ lt_irrefl _ (t _ u).1
  let F := fun j ↦ if j=i then g else G j
  let W := fun j ↦ if j=i then v else V j
  have q (j) (m : j ∈ I) : F j = G j ∧ W j = V j :=
    ⟨ite_eq_right (t j m).1.ne,ite_eq_right (t j m).1.ne⟩
  refine ⟨insert i I,F,W,?_,?_⟩
  · intro j l
    rcases Finset.mem_insert.mp l with rfl|m
    · rw [show F j = g from ite_eq_left rfl,show W j = v from ite_eq_left rfl]
      exact ⟨Nat.lt_succ_self _,⟨_,d⟩,z,u,r,b⟩
    rw [(q j m).1,(q j m).2]
    exact ⟨Nat.lt_succ_of_lt (t j m).1,(t j m).2⟩
  rw [Finset.sum_insert a,add_comm,← e,show W i = v from ite_eq_left rfl]
  exact congrArg (· + Univalent.Punctured.loss v)
    (Finset.sum_congr rfl fun j l ↦ by rw [(q j l).2])

public theorem bound (h : Budget c R β k B) (p : 0 ≤ β) (q : β ≤ 1/4) :
    B ≤ 10^23*β := by
  obtain ⟨I,G,V,t,rfl⟩ := h
  have b (i) (m : i ∈ I) : 1-‖V i‖ ≤ β^2 := (t i m).2.2.2.2.2
  have d : Family I c G V := by
    refine ⟨fun i m ↦ ?_,fun i m ↦ mem_ball_zero_iff.mp (t i m).2.2.2.1,
      fun i m ↦ ?_,fun i m ↦ (t i m).2.2.2.2.1,?_⟩
    · obtain ⟨f,y⟩ := (t i m).2.1
      exact y.source
    · intro z
      have y := b i m
      rw [z,norm_zero] at y
      linarith only [y,pow_le_pow_left₀ p q 2]
    intro i m j w e
    obtain ⟨f,y⟩ := (t i m).2.1
    obtain ⟨φ,z⟩ := (t j w).2.1
    rcases e.lt_or_gt with v|v
    · exact (t j w).2.2.1.exclude y v
    exact y.earlier z v
  exact d.sum p q b

end Budget

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
