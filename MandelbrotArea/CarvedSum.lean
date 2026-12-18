module

public import MandelbrotArea.CarvedMark
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform bound on the sum over the cuts already made
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {G : ℕ → ℂ → ℂ} {V₀ : ℕ → ℂ}

public lemma ordered (h : ∀ i ∈ I, Payment c R τ i (G i) (V₀ i)) :
    Univalent.Packing.Ordered I (fun i ↦ Univalent.turn (G i) c (V₀ i) (τ*R^2))
      (fun i ↦ weight (G i) (V₀ i) R τ) := by
  refine ⟨fun i m ↦ (h i m).mark.turns,fun i m ↦ (h i m).mark.zero,?_,
    fun i m ↦ (h i m).mark.size (h i m).far,fun i m ↦ (h i m).nonneg,
    fun i m ↦ (h i m).gross⟩
  intro i m j l u
  obtain ⟨f,a⟩ := (h i m).chart
  obtain ⟨g,b⟩ := (h j l).chart
  have t := (h i m).mark.miss (a.earlier b u)
  simpa only [Univalent.turn,mul_zero] using t

@[expose] public def Account (c : ℂ) (R τ : ℝ) (n : ℕ) (B : ℝ) :=
  ∃ (I : Finset ℕ) (G : ℕ → ℂ → ℂ) (V : ℕ → ℂ),
    (∀ i ∈ I, i < n ∧ Payment c R τ i (G i) (V i)) ∧
    (∑ i ∈ I, weight (G i) (V i) R τ ^ 2) = B

public lemma Account.zero (c : ℂ) (R τ : ℝ) : Account c R τ 0 0 :=
  ⟨∅,fun _ _ ↦ 0,fun _ ↦ 0,fun _ h ↦ (Finset.notMem_empty _ h).elim,Finset.sum_empty⟩

public lemma Account.skip (h : Account c R τ i B) : Account c R τ (i+1) B := by
  obtain ⟨I,G,V,t,e⟩ := h
  exact ⟨I,G,V,fun j l ↦ ⟨Nat.lt_succ_of_lt (t j l).1,(t j l).2⟩,e⟩

public lemma Account.add (h : Account c R τ i B) (d : Payment c R τ i g v) :
    Account c R τ (i+1) (B + weight g v R τ ^ 2) := by
  obtain ⟨I,G,V,t,e⟩ := h
  have a : i ∉ I := fun u ↦ lt_irrefl _ (t _ u).1
  let F := fun j ↦ if j=i then g else G j
  let W := fun j ↦ if j=i then v else V j
  have q (j) (m : j ∈ I) : F j = G j ∧ W j = V j :=
    ⟨ite_eq_right (t j m).1.ne,ite_eq_right (t j m).1.ne⟩
  refine ⟨insert i I,F,W,?_,?_⟩
  · intro j l
    rcases Finset.mem_insert.mp l with rfl|m
    · simpa [F,W] using d
    rw [(q j m).1,(q j m).2]
    exact ⟨Nat.lt_succ_of_lt (t j m).1,(t j m).2⟩
  rw [Finset.sum_insert a,add_comm,← e,show F i = g from ite_eq_left rfl,
    show W i = v from ite_eq_left rfl]
  exact congrArg (· + weight g v R τ ^ 2) (Finset.sum_congr rfl fun j l ↦
    by rw [(q j l).1,(q j l).2])

@[expose] public def Budget (C : ℝ) :=
  0 < C ∧ ∀ {c R τ i B}, Account c R τ i B → B ≤ C

public theorem budget : ∃ C, Budget C := by
  obtain ⟨C,p,u⟩ := square_packing
  refine ⟨C,p,?_⟩
  intro c R τ i B h
  obtain ⟨I,G,V,t,rfl⟩ := h
  exact u (ordered (G:=G) (V₀:=V) fun i m ↦ (t i m).2)

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
