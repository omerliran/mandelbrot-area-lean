module

public import MandelbrotArea.RimReturnExteriorPacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# Ordered cuts for inverse charts with two common omitted points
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

namespace Exterior
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

public structure Pins (c x y : ℂ) (B r : ℝ) : Prop where
  ne : y ≠ x
  one : 1 ≤ B
  base : dist c x ≤ B*dist y x
  scale : dist y x ≤ B*r

public structure Entry (c x y : ℂ) (B r R : ℝ) (i : ℕ) (g : ℂ → ℂ) (v : ℂ) : Prop where
  chart : ∃ f, Chart c R i f g
  mem : v ∈ disk
  value : g v = c
  into : MapsTo g disk (ambient x y)
  far : priceCap B*r < dist (g 0) c

@[expose] public def History (c x y : ℂ) (B r R : ℝ) (n : ℕ) (A : ℝ) :=
  ∃ (I : Finset ℕ) (Y : ℕ → ℂ → ℂ) (X : ℕ → ℂ),
    (∀ i ∈ I, i < n ∧ Entry c x y B r R i (Y i) (X i)) ∧ cost I X = A

public lemma History.zero (c x y : ℂ) (B r R : ℝ) : History c x y B r R 0 0 :=
  ⟨∅,fun _ _ ↦ 0,fun _ ↦ 0,fun _ h ↦ (Finset.notMem_empty _ h).elim,Finset.sum_empty⟩

public lemma History.skip (h : History c x y B r R i A) : History c x y B r R (i+1) A := by
  obtain ⟨I,Y,X,t,e⟩ := h
  exact ⟨I,Y,X,fun j l ↦ ⟨Nat.lt_succ_of_lt (t _ l).1,(t _ l).2⟩,e⟩

public lemma History.add (h : History c x y B r R i A)
    (d : Entry c x y B r R i g v) :
    History c x y B r R (i+1) (A + Punctured.loss v) := by
  obtain ⟨I,Y,X,t,e⟩ := h
  have a : i ∉ I := fun u ↦ lt_irrefl _ (t _ u).1
  let F := fun j ↦ if j=i then g else Y j
  let W := fun j ↦ if j=i then v else X j
  have q (j) (m : j ∈ I) : F j = Y j ∧ W j = X j :=
    ⟨ite_eq_right (t j m).1.ne,ite_eq_right (t j m).1.ne⟩
  refine ⟨insert i I,F,W,?_,?_⟩
  · intro j l
    rcases Finset.mem_insert.mp l with rfl|m
    · simpa [F,W] using d
    rw [(q j m).1,(q j m).2]
    exact ⟨Nat.lt_succ_of_lt (t j m).1,(t j m).2⟩
  rw [← e,cost,cost,Finset.sum_insert a,add_comm,show W i = v from ite_eq_left rfl]
  exact congrArg (· + Punctured.loss v)
    (Finset.sum_congr rfl fun j l ↦ by rw [(q j l).2])

public lemma History.nonneg (h : History c x y B r R i A) : 0 ≤ A := by
  obtain ⟨I,Y,X,_,rfl⟩ := h
  exact cost_nn I X

public theorem History.bound (h : History c x y B r R i A)
    (p : Pins c x y B r) : A ≤ 1/100 := by
  obtain ⟨I,Y,X,t,rfl⟩ := h
  have u (j) (m : j ∈ I) := (t j m).2
  apply packing (Y:=Y) _ p.ne p.one p.base p.scale (fun j l ↦ (u j l).far)
  refine ⟨fun j l ↦ ?_,fun j l ↦ (u j l).into,fun j l ↦ (u j l).mem,
    fun j l ↦ (u j l).value,?_⟩
  · obtain ⟨_,b⟩ := (u j l).chart
    exact b.source
  intro j m l w y
  obtain ⟨_,a⟩ := (u j m).chart
  obtain ⟨_,b⟩ := (u l w).chart
  exact a.earlier b y

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
