module

public import MandelbrotArea.RimReturnShapeSlope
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
# Control of all cuts on a prescribed inverse domain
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

namespace Shape

/-- The entire inverse orbit before the landing lies outside the
chosen target and stays at least R from zero. -/
@[expose] public def Outside (c : ℂ) (R : ℝ) (F : ℂ → ℂ) (i : ℕ) (x : ℂ) :=
  ∀ j < i, R ≤ ‖(quad c)^[j] x‖ ∧ (quad c)^[j] x ∉ F '' disk

@[expose] public def Stored (c : ℂ) (R : ℝ) (F : ℂ → ℂ) (i : ℕ) (g : ℂ → ℂ) :=
  ∃ f, Chart c R i f g ∧ MapsTo f disk (F '' disk)

public lemma Outside.excludes (a : Outside c R F j x) (b : Stored c R F i g)
    (k : i < j) : x ∉ g '' disk := by
  obtain ⟨f,p,q⟩ := b
  rintro ⟨v,m,rfl⟩
  exact (a _ k).2 (by rw [p.solves _ m];exact q m)

public lemma Stored.earlier (a : Stored c R F i g) (b : Stored c R F j f)
    (k : j < i) : f 0 ∉ g '' disk := by
  obtain ⟨_,p,_⟩ := a
  obtain ⟨_,q,_⟩ := b
  exact p.earlier q k

/-- A record of encounters on a separated backward orbit. The common
bound β is free to shrink with the scale. -/
@[expose] public def Record (c : ℂ) (R : ℝ) (F : ℂ → ℂ) (β : ℝ) (n : ℕ) (B : ℝ) :=
  ∃ (I : Finset ℕ) (G : ℕ → ℂ → ℂ) (V : ℕ → ℂ),
    (∀ i ∈ I, i < n ∧ Stored c R F i (G i) ∧
      Outside c R F i (G i 0) ∧ V i ∈ disk ∧ G i (V i) = c ∧ 1-‖V i‖ ≤ β^2) ∧
    (∑ i ∈ I, Univalent.Punctured.loss (V i)) = B

namespace Record

public lemma zero (c : ℂ) (R : ℝ) (F : ℂ → ℂ) (β : ℝ) : Record c R F β 0 0 :=
  ⟨∅,fun _ _ ↦ 0,fun _ ↦ 0,fun _ h ↦ (Finset.notMem_empty _ h).elim,Finset.sum_empty⟩

public lemma skip (h : Record c R F β i B) : Record c R F β (i+1) B := by
  obtain ⟨I,G,V,t,e⟩ := h
  exact ⟨I,G,V,fun j l ↦ ⟨Nat.lt_succ_of_lt (t j l).1,(t j l).2⟩,e⟩

public lemma add (h : Record c R F β i B) (d : Stored c R F i g)
    (z : Outside c R F i (g 0)) (u : v ∈ disk) (r : g v = c) (b : 1-‖v‖ ≤ β^2) :
    Record c R F β (i+1) (B + Univalent.Punctured.loss v) := by
  obtain ⟨I,G,V,t,e⟩ := h
  have a : i ∉ I := fun u ↦ lt_irrefl _ (t _ u).1
  let U := fun j ↦ if j=i then g else G j
  let W := fun j ↦ if j=i then v else V j
  have q (j) (m : j ∈ I) : U j = G j ∧ W j = V j :=
    ⟨ite_eq_right (t j m).1.ne,ite_eq_right (t j m).1.ne⟩
  refine ⟨insert i I,U,W,?_,?_⟩
  · intro j l
    rcases Finset.mem_insert.mp l with rfl|m
    · rw [show U j = g from ite_eq_left rfl,show W j = v from ite_eq_left rfl]
      exact ⟨Nat.lt_succ_self _,d,z,u,r,b⟩
    rw [(q j m).1,(q j m).2]
    exact ⟨Nat.lt_succ_of_lt (t j m).1,(t j m).2⟩
  rw [Finset.sum_insert a,add_comm,← e,show W i = v from ite_eq_left rfl]
  exact congrArg (· + Univalent.Punctured.loss v)
    (Finset.sum_congr rfl fun j l ↦ by rw [(q j l).2])

public theorem bound (h : Record c R F β k B) (p : 0 ≤ β) (q : β ≤ 1/4) :
    B ≤ 10^23*β := by
  obtain ⟨I,G,V,t,rfl⟩ := h
  have b (i) (m : i ∈ I) : 1-‖V i‖ ≤ β^2 := (t i m).2.2.2.2.2
  have d : Family I c G V := by
    refine ⟨fun i m ↦ ?_,fun i m ↦ mem_ball_zero_iff.mp (t i m).2.2.2.1,
      fun i m ↦ ?_,fun i m ↦ (t i m).2.2.2.2.1,?_⟩
    · obtain ⟨f,y,_⟩ := (t i m).2.1
      exact y.source
    · intro z
      have y := b i m
      rw [z,norm_zero] at y
      linarith only [y,pow_le_pow_left₀ p q 2]
    intro i m j w e
    have y := (t i m).2.1
    have z := (t j w).2.1
    rcases e.lt_or_gt with v|v
    · exact (t j w).2.2.1.excludes y v
    exact y.earlier z v
  exact d.sum p q b

end Record


end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
