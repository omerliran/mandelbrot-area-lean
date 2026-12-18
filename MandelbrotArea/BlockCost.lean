module

public import MandelbrotArea.PairedReturns
public import MandelbrotArea.VisitLog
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
# The cost in a short time interval

If the first visits at the larger radius are delayed, inverse
derivatives at the smaller radius decrease geometrically within a
block. The estimate applies to arbitrary subsets of visits.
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

variable {M k' : ℕ} {s : ℕ}

public lemma short_cost (w : 0 ≤ B) (v : ∀ i, 0 ≤ F i)
    (t : ∀ i < n, F i ≤ B) (u : ∀ i j, i < j → j < n → 0 < F i → 2*F j ≤ F i) :
    ∑ i ∈ Finset.range n, F i ≤ 2*B := by
  induction n generalizing B F with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have a := t 0 (by omega)
    have b := fun i j (p : i < j) (q : j < n) ↦
      u (i+1) (j+1) (by omega) (by omega)
    rcases (v 0).eq_or_lt with e|p
    · rw [← e,add_zero]
      exact ih (F:=fun i ↦ F (i+1)) w (fun _ ↦ v _) (fun _ h ↦ t _ (by omega)) b
    have g := ih (F:=fun i ↦ F (i+1)) (half_pos p).le (fun _ ↦ v _)
      (fun i h ↦ (le_div_iff₀' two_pos).mpr (u 0 (i+1) (by omega) (by omega) p)) b
    linarith

public theorem cost_blocks (v : ∀ i, 0 ≤ F i)
    (u : ∀ i j, i < j → j-i < s → 0 < F i → 2*F j ≤ F i)
    (w : 0 ≤ B) (t : ∀ i < n, F i ≤ B) (l : n ≤ s*k) :
    ∑ i ∈ Finset.range n, F i ≤ 2*(k:ℝ)*B := by
  induction k generalizing n with
  | zero =>
    have d : n = 0 := by omega
    simp [d]
  | succ k ih =>
    rw [Nat.mul_succ] at l
    rcases le_or_gt n (s*k) with d|d
    · refine (ih t d).trans ?_
      push_cast
      linarith
    have a := ih (n:=s*k) (fun i h ↦ t _ (h.trans d)) le_rfl
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le d.le
    have b := short_cost (F:=fun i ↦ F (s*k+i)) (n:=m) w (fun _ ↦ v _)
      (fun i h ↦ t _ (by omega)) (fun i j p q ↦ u _ _ (by omega) (by omega))
    rw [Finset.sum_range_add]
    push_cast
    linarith

public lemma two_inverse (h : InfiniteReturns c) (p : 0 < R) (u : i < j)
    (a : clearance c (j-i) (5*R)) (l : ‖critical i c‖ ≤ R) (b : ‖critical j c‖ ≤ R) :
    2*‖(dyn c j)⁻¹‖ ≤ ‖(dyn c i)⁻¹‖ := by
  rw [norm_inv,norm_inv,← div_eq_mul_inv,inv_eq_one_div,
    div_le_div_iff₀ (norm_pos_iff.mpr (h.nonzero _)) (norm_pos_iff.mpr (h.nonzero _)),one_mul]
  exact Visits.doubling h p u a l b

public theorem subset_cost (h : InfiniteReturns c) (p : 0 < R) (a : clearance c (s-1) (5*R))
    (v : ∀ i ∈ I, i < n ∧ ‖critical i c‖ ≤ R)
    (w : 0 ≤ B) (u : ∀ i ∈ I, ‖(dyn c i)⁻¹‖ ≤ B) (l : n ≤ s*k) :
    ∑ i ∈ I, ‖(dyn c i)⁻¹‖ ≤ 2*(k:ℝ)*B := by
  let F (i) := if i ∈ I then ‖(dyn c i)⁻¹‖ else 0
  have o (i) : 0 ≤ F i := by unfold F; split <;> positivity
  have b : I ⊆ Finset.range n := fun _ y ↦ Finset.mem_range.mpr (v _ y).1
  have m : ∑ i ∈ I, ‖(dyn c i)⁻¹‖ = ∑ i ∈ Finset.range n, F i := by
    rw [← Finset.sum_subset b (f:=F) (fun _ _ y ↦ ite_eq_right y)]
    exact Finset.sum_congr rfl fun _ y ↦ (ite_eq_left y).symm
  rw [m]
  apply cost_blocks o _ w _ l
  · intro i j r t e
    by_cases y : i ∈ I
    · by_cases z : j ∈ I
      · simp only [F,ite_eq_left y,ite_eq_left z]
        exact two_inverse h p r (fun _ k ↦ a _ (by omega)) (v _ y).2 (v _ z).2
      have d : F j = 0 := ite_eq_right z
      simpa [d] using e.le
    have d : F i = 0 := ite_eq_right y
    exact (e.ne' d).elim
  intro i _
  unfold F
  split
  · exact u _ (by assumption)
  exact w

end
end MandelbrotArea.Periods.Renorm.Contraction
