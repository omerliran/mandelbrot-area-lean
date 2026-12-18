module

public import MandelbrotArea.CriticalRim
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
# Retaining the strict exponent for the variable targets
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

variable {α β κ σ : ℝ}
open Rigidity

/-- These records only depend on the source sheet and the common normalization. -/
public structure Entry (c : ℂ) (R τ : ℝ) (i : ℕ) (F : ℂ → ℂ) (W : ℝ) : Prop where
  branch : ∃ f g v, Chart c R i f g ∧ Univalent.Mark g c v (τ*R^2) ∧
    F = Univalent.turn g c v (τ*R^2)
  small : ‖F 0‖ ≤ 2
  pos : 0 < W
  paid : Univalent.Paid F W

public lemma Entry.regular {F : ℂ → ℂ} {W : ℝ} (d : Entry c R τ i F W) :
    Univalent.Sheet F ∧ 0 ∉ F '' disk := by
  obtain ⟨_,_,_,_,m,rfl⟩ := d.branch
  exact ⟨m.turns,m.zero⟩

public lemma Entry.earlier {F G : ℂ → ℂ} {W Z : ℝ} (d : Entry c R τ i F W)
    (h : Entry c R τ j G Z) (t : j < i) : G 0 ∉ F '' disk := by
  obtain ⟨_,_,_,a,m,rfl⟩ := d.branch
  obtain ⟨_,_,_,b,_,rfl⟩ := h.branch
  simpa only [Univalent.turn,mul_zero,disk] using m.miss (a.earlier b t)

@[expose] public def massUnit (g : ℂ → ℂ) (v : ℂ) (R τ σ : ℝ) :=
  (σ/2) * weight g v R τ

public lemma Visit.entry (h : Visit c R τ i f g v) (s : InfiniteReturns c)
    (p : 0 < R) (q : 0 < τ) (l : 1/2 ≤ ‖v‖) (a : Short σ τ) :
    Entry c R τ i (Univalent.turn g c v (τ*R^2)) (massUnit g v R τ σ) :=
  ⟨⟨f,g,v,h.chart,h.mark p q l,rfl⟩,(h.mark p q l).size (h.far l),
    mul_pos (half_pos a.1) (h.wt p q),h.loads s p q l a⟩

@[expose] public def Bill (c : ℂ) (R τ α : ℝ) (n : ℕ) (B : ℝ) :=
  ∃ (I : Finset ℕ) (F : ℕ → ℂ → ℂ) (W : ℕ → ℝ),
    (∀ i ∈ I, i < n ∧ Entry c R τ i (F i) (W i)) ∧ (∑ i ∈ I, W i ^ α) = B

public lemma Bill.zero (c : ℂ) (R τ α : ℝ) : Bill c R τ α 0 0 :=
  ⟨∅,fun _ _ ↦ 0,fun _ ↦ 0,fun _ h ↦ (Finset.notMem_empty _ h).elim,Finset.sum_empty⟩

public lemma Bill.skip (h : Bill c R τ α i B) : Bill c R τ α (i+1) B := by
  obtain ⟨I,F,W,t,e⟩ := h
  exact ⟨I,F,W,fun j l ↦ ⟨Nat.lt_succ_of_lt (t j l).1,(t j l).2⟩,e⟩

public lemma Bill.add {W₀ : ℝ} (h : Bill c R τ α i B) (d : Entry c R τ i g W₀) :
    Bill c R τ α (i+1) (B + W₀^α) := by
  obtain ⟨I,G,V,t,e⟩ := h
  have a : i ∉ I := fun u ↦ lt_irrefl _ (t _ u).1
  let F := fun j ↦ if j=i then g else G j
  let W := fun j ↦ if j=i then W₀ else V j
  have q (j) (m : j ∈ I) : F j = G j ∧ W j = V j :=
    ⟨ite_eq_right (t j m).1.ne,ite_eq_right (t j m).1.ne⟩
  refine ⟨insert i I,F,W,?_,?_⟩
  · intro j l
    rcases Finset.mem_insert.mp l with rfl|m
    · simpa [F,W] using d
    rw [(q j m).1,(q j m).2]
    exact ⟨Nat.lt_succ_of_lt (t j m).1,(t j m).2⟩
  rw [Finset.sum_insert a,add_comm,← e,show W i = W₀ from ite_eq_left rfl]
  exact congrArg (· + W₀^α) (Finset.sum_congr rfl fun j l ↦ by rw [(q j l).2])

public structure Saving (α C : ℝ) : Prop where
  gt : 1 < α
  lt : α < 2
  pos : 0 < C
  bound : ∀ {c R τ i B}, Bill c R τ α i B → B ≤ C

public theorem saving : ∃ α C, Saving α C := by
  obtain ⟨α,C,a,b,p,h⟩ := Univalent.Packing.packing
  refine ⟨α,C,a,b,p,?_⟩
  intro c R τ i B d
  obtain ⟨I,F,W,t,rfl⟩ := d
  exact h (F:=F) ⟨fun _ m ↦ (t _ m).2.regular.1,fun _ m ↦ (t _ m).2.regular.2,
    fun _ m _ l u ↦ (t _ m).2.earlier (t _ l).2 u,fun _ m ↦ (t _ m).2.small,
    fun _ m ↦ (t _ m).2.pos.le,fun _ m ↦ (t _ m).2.paid⟩

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
