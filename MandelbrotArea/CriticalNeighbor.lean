module

public import MandelbrotArea.CriticalCloseness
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
Quantitative location and derivative bounds for earlier critical values
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

public theorem different (s : InfiniteReturns c) (l : i < n) : critical i c ≠ critical n c := by
  intro a
  obtain ⟨r,p,_,h⟩ := Contraction.avoid_finite s one_pos (Finset.range n)
  obtain ⟨k,b⟩ := recurrent s p
  suffices ∀ k, r < ‖critical k c‖ from (this k).not_ge b.le
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k n with w|w
    · exact h _ (Finset.mem_range.mpr w)
    have t : critical (k-n+i) c = critical k c := by
      rw [critical_eq,iterate_add_apply,← critical_eq,a,critical_eq,
        ← iterate_add_apply,Nat.sub_add_cancel w,← critical_eq]
    exact t ▸ ih (k-n+i) (by omega)

@[expose] public def Near (c : ℂ) (n q k : ℕ) :=
  k < q ∧ ∀ l < q, dist (critical k c) (critical n c) ≤ dist (critical l c) (critical n c)

public lemma nearest (c : ℂ) (n : ℕ) (p : 0 < q) : ∃ k, Near c n q k := by
  obtain ⟨k,l,h⟩ := (Finset.range q).exists_min_image
    (fun k ↦ dist (critical k c) (critical n c)) ⟨0,Finset.mem_range.mpr p⟩
  exact ⟨k,Finset.mem_range.mp l,fun _ u ↦ h _ (Finset.mem_range.mpr u)⟩

public lemma segment (s : InfiniteReturns c) (l : i < n)
    (p : 0 < R) (v : ∀ k < n-i, R ≤ dist (critical k c) (critical n c)) :
    R * ‖dyn c i‖ ≤ 4 * (dist (critical i c) (critical n c) + R) * ‖dyn c n‖ := by
  have u : (quad c)^[n-i] (critical i c) = critical n c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq]
  have t : dyn c n = mulAt c (critical i c) (n-i) * dyn c i := by
    rw [critical_eq]
    have j := NeutralCycle.weight_add c c (n-i) i
    rw [Nat.sub_add_cancel l.le] at j
    exact j
  have b := enclosure s (by omega) p u v
  rw [t,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

public lemma Near.previous_slope (h : Near c n n k) (s : InfiniteReturns c) :
    ‖dyn c k‖ ≤ 8*‖dyn c n‖ := by
  have d := dist_pos.mpr (different s h.1)
  apply le_of_mul_le_mul_left _ d
  have u := segment s h.1 d (fun j l ↦ h.2 j (by omega))
  linarith

public theorem contracted (s : InfiniteReturns c) (l : i < n)
    (b : 8 * ‖dyn c n‖ ≤ ‖dyn c i‖) :
    ∃ k < n-i, dist (critical k c) (critical n c) * ‖dyn c i‖ ≤
      8 * dist (critical i c) (critical n c) * ‖dyn c n‖ := by
  obtain ⟨k,a⟩ := nearest c n (Nat.sub_pos_of_lt l)
  have d := dist_pos.mpr (different s (a.1.trans_le (Nat.sub_le n i)))
  have u := segment s l d a.2
  exact ⟨k,a.1,by linarith only [u,mul_le_mul_of_nonneg_left b d.le]⟩

end
end MandelbrotArea.Periods.Renorm.Visits
