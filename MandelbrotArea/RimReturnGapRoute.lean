module

public import MandelbrotArea.RimReturnGapMass
import Ray.Analytic.Log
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
# Two-sided omission by cutting off the endpoint during lifting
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

/-- Before the cut at a depth i, positive intermediate iterates
already avoid the endpoint y. The cut at y includes the zeroth
iterate whenever i is positive. -/
public structure Route (c y : ℂ) (d : ℝ) (i : ℕ) (g : ℂ → ℂ) : Prop where
  sheet : Sheet g
  endAt : (quad c)^[i] (g 0) = y
  target : ∀ z ∈ disk, (quad c)^[i] (g z) ∈ ball y d
  away : ∀ j < i, d ≤ dist ((quad c)^[j] (g 0)) y
  injects : InjOn ((quad c)^[i] ∘ g) disk

@[expose] public def Clear (c y : ℂ) (b i : ℕ) (g : ℂ → ℂ) :=
  ∀ j, b ≤ j → j < i → ∀ z ∈ disk, (quad c)^[j] (g z) ≠ y

public lemma Route.misses (h : Route c y d i g)
    (t : Route c y d j G) (s : Clear c y b i g) (l : b ≤ j) (k : i ≠ j) :
    G 0 ∉ g '' disk := by
  rintro ⟨u,m,e⟩
  rcases k.lt_or_gt with r|r
  · have a := h.target _ m
    rw [e] at a
    exact (mem_ball.mp a).not_ge (t.away _ r)
  exact s j l r u m (by rw [e,t.endAt])

public lemma Route.carve (h : Route c y d i g)
    (a : Sheet φ) (e : φ 0 = 0) (t : MapsTo φ disk disk) :
    Route c y d i (g ∘ φ) := by
  refine ⟨⟨fun z b ↦ (h.sheet.ana _ (t b)).comp (a.ana _ b),
    fun _ l _ w q ↦ a.inj l w (h.sheet.inj (t l) (t w) q)⟩,?_,
    fun _ b ↦ h.target _ (t b),?_,
    fun _ l _ w q ↦ a.inj l w (h.injects (t l) (t w) q)⟩
  · rw [comp_apply,e,h.endAt]
  intro j m
  rw [comp_apply,e]
  exact h.away _ m

public lemma Clear.carve (s : Clear c y b i g) (t : MapsTo φ disk disk) :
    Clear c y b i (g ∘ φ) := fun j l r _ m ↦ s j l r _ (t m)

/-- The record at the endpoint y starts with depth 1.
The record at the critical value c starts with depth 0. -/
@[expose] public def Book (c y a₀ : ℂ) (d : ℝ) (b n : ℕ) (B : ℝ) :=
  ∃ (I : Finset ℕ) (G : ℕ → ℂ → ℂ) (V : ℕ → ℂ),
    (∀ i ∈ I, i < n ∧ b ≤ i ∧ Route c y d i (G i) ∧ Clear c y b i (G i) ∧
      V i ∈ disk ∧ V i ≠ 0 ∧ G i (V i) = a₀) ∧
    (∑ i ∈ I, Univalent.Punctured.loss (V i)) = B

namespace Book

public lemma empty (c y a₀ : ℂ) (d : ℝ) (b : ℕ) : Book c y a₀ d b 0 0 :=
  ⟨∅,fun _ _ ↦ 0,fun _ ↦ 0,fun _ h ↦ (Finset.notMem_empty _ h).elim,Finset.sum_empty⟩

public lemma skip (h : Book c y a₀ d b i B) : Book c y a₀ d b (i+1) B := by
  obtain ⟨I,G,V,t,e⟩ := h
  exact ⟨I,G,V,fun j l ↦ ⟨Nat.lt_succ_of_lt (t j l).1,(t j l).2⟩,e⟩

public lemma add (h : Book c y a₀ d b i B) (l : b ≤ i) (d₀ : Route c y d i g)
    (z : Clear c y b i g) (u : v ∈ disk) (p : v ≠ 0) (r : g v = a₀) :
    Book c y a₀ d b (i+1) (B + Univalent.Punctured.loss v) := by
  obtain ⟨I,G,V,t,e⟩ := h
  have a : i ∉ I := fun u ↦ lt_irrefl _ (t _ u).1
  let F := fun j ↦ if j=i then g else G j
  let W := fun j ↦ if j=i then v else V j
  have q (j) (m : j ∈ I) : F j = G j ∧ W j = V j :=
    ⟨ite_eq_right (t j m).1.ne,ite_eq_right (t j m).1.ne⟩
  refine ⟨insert i I,F,W,?_,?_⟩
  · intro j s
    rcases Finset.mem_insert.mp s with rfl|m
    · rw [show F j = g from ite_eq_left rfl,show W j = v from ite_eq_left rfl]
      exact ⟨Nat.lt_succ_self _,l,d₀,z,u,p,r⟩
    rw [(q j m).1,(q j m).2]
    exact ⟨Nat.lt_succ_of_lt (t j m).1,(t j m).2⟩
  rw [Finset.sum_insert a,add_comm,← e,show W i = v from ite_eq_left rfl]
  exact congrArg (· + Univalent.Punctured.loss v)
    (Finset.sum_congr rfl fun j l ↦ by rw [(q j l).2])

public theorem bound (h : Book c y a₀ d b n B) : B ≤ 10^23 := by
  obtain ⟨I,G,V,t,rfl⟩ := h
  apply mass (c:=a₀) (G:=G)
  refine ⟨fun i m ↦ (t i m).2.2.1.sheet,
    fun i m ↦ mem_ball_zero_iff.mp (t i m).2.2.2.2.1,
    fun i m ↦ (t i m).2.2.2.2.2.1,fun i m ↦ (t i m).2.2.2.2.2.2,?_⟩
  intro i m j w e
  exact (t i m).2.2.1.misses (t j w).2.2.1 (t i m).2.2.2.1 (t j w).2.1 e

end Book

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
