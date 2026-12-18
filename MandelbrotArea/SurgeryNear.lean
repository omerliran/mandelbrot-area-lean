module

public import MandelbrotArea.SurgeryDeflate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A finite list of all nearby roots with multiplicities
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Detector

/-- A list with repetitions. The number of nearby roots, including
multiplicity, is paid for by a geometric gain at each division. -/
public structure Reduction (f g : ℂ → ℂ) {k : ℕ} (X : Fin k → ℂ) (n : ℕ) : Prop where
  left : k ≤ n
  control : Control g n
  free : ∀ z, ‖z‖ < 1/4 → g z ≠ 0
  proper : ∀ i, X i ≠ 0
  near : ∀ i, ‖X i‖ < 1/4 ∧ f (X i) = 0
  finds : ∀ z, ‖z‖ < 1/4 → f z = 0 → ∃ i, X i = z
  split : ∀ m : ℕ, logarithmic f m + ∑ i, (X i ^ (m+1))⁻¹ = logarithmic g m

public lemma Control.weaken (b : Control f n) (h : n ≤ m) : Control f m :=
  ⟨b.analytic,b.nonzero,fun z v ↦ (b.bounded z v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (norm_nonneg _))⟩

public lemma Control.finish (b : Control f n) (h : ∀ z, ‖z‖ < 1/4 → f z ≠ 0) :
    Reduction f f (Fin.elim0 : Fin 0 → ℂ) n :=
  ⟨Nat.zero_le _,b,h,fun i ↦ i.elim0,fun i ↦ i.elim0,
    fun z m y ↦ (h z m y).elim,by simp⟩

public lemma Control.prepend {X : Fin k → ℂ} (b : Control f (n+1)) (h : f a = 0)
    (d : ‖a‖ < 1/4) (p : Reduction (dslope f a) g X n) :
    Reduction f g (Fin.cons a X : Fin (k+1) → ℂ) (n+1) := by
  refine ⟨Nat.succ_le_succ p.left,p.control.weaken (Nat.le_succ _),p.free,?_,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.cons_zero] using (b.origin h).1
    simpa only [Fin.cons_succ] using p.proper j
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.cons_zero] using And.intro d h
    rw [Fin.cons_succ,← divide h,(p.near j).2,mul_zero]
    exact ⟨(p.near j).1,rfl⟩
  · intro z m y
    rw [← divide h,mul_eq_zero,sub_eq_zero] at y
    rcases y with rfl|y
    · exact ⟨0,Fin.cons_zero ..⟩
    obtain ⟨j,w⟩ := p.finds z m y
    exact ⟨j.succ,(Fin.cons_succ ..).trans w⟩
  intro m
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [← add_assoc,b.log_remove h,p.split]

public theorem Control.peel (b : Control f n) :
    ∃ (k : ℕ) (X : Fin k → ℂ) (g : ℂ → ℂ), Reduction f g X n := by
  induction n generalizing f with
  | zero =>
    refine ⟨0,_,_,b.finish fun z d h ↦ ?_⟩
    exact (lt_irrefl _ (b.exists_step h d))
  | succ n ih =>
    by_cases v : ∀ z, ‖z‖ < 1/4 → f z ≠ 0
    · exact ⟨0,_,_,b.finish v⟩
    push Not at v
    obtain ⟨z,d,h⟩ := v
    obtain ⟨k,X,g,p⟩ := ih (b.reduce h d)
    exact ⟨_,_,_,b.prepend h d p⟩

end Detector

end
end MandelbrotArea.Periods.Surgery
