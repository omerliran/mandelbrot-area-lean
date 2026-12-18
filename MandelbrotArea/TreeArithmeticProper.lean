module

public import MandelbrotArea.TreeInverseDivergence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Proper fractions with monic integral denominators
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

open Polynomial

/-- Values at c of proper rational functions with integral coefficients
and monic denominator. This is a nonunital ring unless c is integral. -/
@[expose] public def ProperAt (c z : ℂ) : Prop :=
  ∃ P Q : ℤ[X], Q.Monic ∧ P.degree < Q.degree ∧
    aeval c Q ≠ 0 ∧ z * aeval c Q = aeval c P

namespace ProperAt

public lemma zero (c : ℂ) : ProperAt c 0 :=
  ⟨0,1,monic_one,by simp,by simp,by simp⟩

public lemma neg (h : ProperAt c a) : ProperAt c (-a) := by
  obtain ⟨P,Q,m,l,d,v⟩ := h
  exact ⟨-P,Q,m,by rwa [degree_neg],d,by rw [neg_mul,v,map_neg]⟩

public lemma add (h : ProperAt c a) (b : ProperAt c z) : ProperAt c (a+z) := by
  obtain ⟨P,Q,m,l,d,v⟩ := h
  obtain ⟨R,S,e,k,u,t⟩ := b
  refine ⟨P*S + Q*R,Q*S,m.mul e,?_,by rw [map_mul]; exact mul_ne_zero d u,?_⟩
  · rw [degree_mul]
    apply (degree_add_le _ _).trans_lt
    rw [degree_mul,degree_mul]
    exact max_lt (WithBot.add_lt_add_right (degree_ne_bot.mpr e.ne_zero) l)
      (WithBot.add_lt_add_left (degree_ne_bot.mpr m.ne_zero) k)
  · simp only [map_mul,map_add]
    linear_combination aeval c S * v + aeval c Q * t

public lemma sub (h : ProperAt c a) (b : ProperAt c z) : ProperAt c (a-z) := by
  rw [sub_eq_add_neg]
  exact h.add b.neg

public lemma mul (h : ProperAt c a) (b : ProperAt c z) : ProperAt c (a*z) := by
  obtain ⟨P,Q,m,l,d,v⟩ := h
  obtain ⟨R,S,e,k,u,t⟩ := b
  refine ⟨P*R,Q*S,m.mul e,?_,by rw [map_mul]; exact mul_ne_zero d u,?_⟩
  · rw [degree_mul,degree_mul]
    exact (add_le_add (le_refl _) k.le).trans_lt
      (WithBot.add_lt_add_right (degree_ne_bot.mpr e.ne_zero) l)
  · rw [map_mul,map_mul,mul_mul_mul_comm,v,t]

public lemma sum {ι : Type} (s : Finset ι) {f : ι → ℂ}
    (h : ∀ i ∈ s, ProperAt c (f i)) : ProperAt c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero c
  | @insert i s e ih =>
    rw [Finset.sum_insert e]
    exact (h _ (Finset.mem_insert_self i s)).add
      (ih fun j k ↦ h j (Finset.mem_insert_of_mem k))

public lemma integral (h : ProperAt c (-1)) : IsIntegral ℤ c := by
  obtain ⟨P,Q,m,l,_,v⟩ := h
  refine ⟨Q+P,m.add_of_left l,?_⟩
  change aeval c (Q+P) = 0
  rw [map_add,← v]
  ring

public lemma critical_ratio (h : critical (i+1) c ≠ 0) :
    ProperAt c (c/critical (i+1) c) := by
  refine ⟨X,gleason (i+1),(gleason_monic _).1,degree_lt_degree ?_,
    by rwa [gleason_eval],?_⟩
  · rw [natDegree_X,(gleason_monic _).2,pow_succ]
    have : 0 < 2^i := Nat.pow_pos (by decide)
    omega
  · rw [gleason_eval,aeval_X,div_mul_cancel₀ _ h]

end ProperAt

end
end MandelbrotArea.Periods.Susceptibility
