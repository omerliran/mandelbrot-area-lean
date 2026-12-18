module

public import MandelbrotArea.InvertedReturn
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
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A power bound for large derivatives at actual returns
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

variable {X : ℕ → ℂ} {F : ℕ → ℝ}

public lemma turns_ordered {G : ℕ → ℂ → ℂ} {V : ℕ → ℂ}
    (h : ∀ i ∈ I, Turn c R τ i (F i) (G i) (V i)) :
    Univalent.Packing.Ordered I (fun i ↦ Univalent.turn (G i) c (V i) (τ*R^2))
      (fun i ↦ charge c τ (F i) i) := by
  refine ⟨fun i m ↦ (h i m).mark.turns,fun i m ↦ (h i m).mark.zero,?_,
    fun i m ↦ (h i m).mark.size (h i m).size,fun i m ↦ (h i m).nn,?_⟩
  · intro i m j l u
    have t := (h i m).mark.miss (earlier_center (h i m).chart (h j l).chart u)
    simpa only [Univalent.turn,mul_zero] using t
  intro i m
  have w := h i m
  exact w.mark.gross w.large w.nn w.paid

public theorem packed_loss :
    ∃ α C : ℝ, 1 < α ∧ α < 2 ∧ 0 < C ∧
      ∀ {c R τ} {I : Finset ℕ} {X : ℕ → ℂ} {F : ℕ → ℝ}, InfiniteReturns c → 0 < R → 0 < τ →
        (∀ i ∈ I, Hit c R τ X i (F i) ∧ 1048576 ≤ τ*R*‖dyn c i‖) →
        ∑ i ∈ I, charge c τ (F i) i ^ α ≤ C := by
  obtain ⟨α,C,l,r,p,b⟩ := Univalent.Packing.packing
  refine ⟨α,C,l,r,p,?_⟩
  intro c R τ I X F h v q t
  have u (i) (a : i ∈ I) := (t i a).1.turn h v q (t i a).2
  choose! G V d using u
  exact b (turns_ordered d)

public theorem Trail.total (h : Trail c R τ X n r) :
    ∃ I F, Intervals c R τ X n r I F ∧
      ∑ i ∈ I, (F i-‖critical i c‖) = 128*R-r := by
  induction h with
  | start => exact ⟨∅,fun _ ↦ 0,⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,fun _ l t ↦ (l.not_ge t).elim⟩,by simp⟩
  | skip _ ih =>
    obtain ⟨I,F,d,e⟩ := ih
    exact ⟨I,F,⟨fun i m ↦ ⟨Nat.lt_succ_of_lt (d.hits _ m).1,(d.hits _ m).2⟩,
      d.order,d.cover⟩,e⟩
  | @drop i a _ b ih =>
    obtain ⟨I,F,t,e⟩ := ih
    refine ⟨_,_,t.add b,?_⟩
    have v : i ∉ I := fun w ↦ lt_irrefl _ (t.hits _ w).1
    have s : (∑ j ∈ I, ((if j=i then a else F j)-‖critical j c‖)) =
        ∑ j ∈ I, (F j-‖critical j c‖) :=
      Finset.sum_congr rfl fun j u ↦ by rw [ite_eq_right (t.hits _ u).1.ne]
    rw [Finset.sum_insert v,s,ite_eq_left rfl,e]
    ring

end
end MandelbrotArea.Periods.Renorm.Contraction
