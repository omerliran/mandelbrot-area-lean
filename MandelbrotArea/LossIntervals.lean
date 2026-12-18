module

public import MandelbrotArea.OrderedLoss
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A partition of a radial interval by successive losses

Each right endpoint is the largest radius retained just before its
return. Each left endpoint is the absolute value of that return.
Times increase strictly from the outer end of the annulus inward.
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

variable {X : ℕ → ℂ}

variable {F : ℕ → ℝ}

public structure Intervals (c : ℂ) (R τ : ℝ) (X : ℕ → ℂ) (n : ℕ) (r : ℝ)
    (I : Finset ℕ) (F : ℕ → ℝ) : Prop where
  hits : ∀ i ∈ I, i < n ∧ Hit c R τ X i (F i) ∧ r ≤ ‖critical i c‖
  order : ∀ i ∈ I, ∀ j ∈ I, i < j → F j ≤ ‖critical i c‖
  cover : ∀ t, r < t → t ≤ 128*R → ∃ i ∈ I, ‖critical i c‖ < t ∧ t ≤ F i

public theorem Intervals.add (t : Intervals c R τ X i r I F) (b : Hit c R τ X i r) :
    Intervals c R τ X (i+1) ‖critical i c‖ (insert i I)
      (fun j ↦ if j = i then r else F j) := by
  let G (j) := if j = i then r else F j
  change Intervals c R τ X (i+1) ‖critical i c‖ (insert i I) G
  have d : G i = r := ite_eq_left rfl
  have f (j) (u : j ∈ I) : G j = F j := ite_eq_right (t.hits j u).1.ne
  refine ⟨fun j u ↦ ?_,fun j u k v l ↦ ?_,fun s g o ↦ ?_⟩
  · rcases Finset.mem_insert.mp u with rfl|w
    · rw [d]
      exact ⟨Nat.lt_succ_self _,b,le_rfl⟩
    rw [f _ w]
    exact ⟨Nat.lt_succ_of_lt (t.hits _ w).1,(t.hits _ w).2.1,b.lt.le.trans (t.hits _ w).2.2⟩
  · rcases Finset.mem_insert.mp u with rfl|w
    · rcases Finset.mem_insert.mp v with rfl|z
      · exact (lt_irrefl _ l).elim
      exact (l.asymm (t.hits _ z).1).elim
    rcases Finset.mem_insert.mp v with rfl|z
    · rw [d]
      exact (t.hits _ w).2.2
    rw [f _ z]
    exact t.order _ w _ z l
  rcases le_or_gt s r with L|L
  · exact ⟨i,Finset.mem_insert_self _ _,g,L.trans d.ge⟩
  obtain ⟨j,e,x,y⟩ := t.cover _ L o
  exact ⟨j,Finset.mem_insert_of_mem e,x,y.trans (f _ e).ge⟩

public theorem Trail.intervals (h : Trail c R τ X n r) :
    ∃ I F, Intervals c R τ X n r I F := by
  induction h with
  | start => exact ⟨∅,fun _ ↦ 0,fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,fun _ l r ↦ (l.not_ge r).elim⟩
  | skip _ ih =>
    obtain ⟨I,F,t⟩ := ih
    exact ⟨I,F,fun i a ↦ ⟨Nat.lt_succ_of_lt (t.hits i a).1,(t.hits i a).2⟩,t.order,t.cover⟩
  | @drop i a _ b ih =>
    obtain ⟨I,F,t⟩ := ih
    exact ⟨_,_,t.add b⟩

public theorem partition :
    ∃ τ : ℝ, 0 < τ ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ X n r I F, Backward c X n ∧
        Intervals c R τ X (n+1) r I F ∧ r < 64*R := by
  obtain ⟨τ,p,t⟩ := ordered_loss
  refine ⟨τ,p,fun c s δ q ↦ ?_⟩
  obtain ⟨R,v,e,X,n,r,x,h,a⟩ := t c s δ q
  obtain ⟨I,F,u⟩ := h.intervals
  exact ⟨R,v,e,X,n,r,I,F,x,u,a⟩

end
end MandelbrotArea.Periods.Renorm.Contraction
