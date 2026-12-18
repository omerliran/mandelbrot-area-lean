module

public import MandelbrotArea.CriticalJump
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
Earlier visits around every return with a small derivative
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

open scoped Classical

@[expose] public def cluster (c : ℂ) (n : ℕ) (r : ℝ) :=
  (Finset.range (n+1)).filter fun i ↦ dist (critical i c) (critical n c) ≤ r*‖critical n c‖ ∧
    ‖dyn c (i+1)‖ ≤ r

/-- A small return derivative forces total derivative of order r already
within relative distance r in the plane, even with every term capped by r. -/
public theorem cluster_mass (s : InfiniteReturns c) (t : r ≤ 1)
    (p : ‖dyn c (n+1)‖ ≤ r) :
    r ≤ 16 * ∑ i ∈ cluster c n r, ‖dyn c (i+1)‖ := by
  let D := cluster c n r
  let A := ‖critical n c‖
  have u : 0 < A := norm_pos_iff.mpr (s.no_center _)
  have y : 0 ≤ r := (norm_nonneg _).trans p
  have step (j : ℕ) (m : j ∈ D) :
      r*A ≤ dist (critical j c) (critical n c) +
        16*A*∑ i ∈ D ∩ Finset.range (j+1), ‖dyn c (i+1)‖ := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have w : j ∈ D ∩ Finset.range (j+1) :=
        Finset.mem_inter.mpr ⟨m,Finset.mem_range.mpr (Nat.lt_succ_self j)⟩
      have b := (Finset.mem_filter.mp m)
      have h : ‖critical j c‖ ≤ 2*A := by
        have e := b.2.1.trans (mul_le_of_le_one_left u.le t)
        rw [dist_eq_norm] at e
        unfold A at *
        linarith [norm_sub_norm_le (critical j c) (critical n c)]
      have o := Finset.single_le_sum (f:=fun i ↦ ‖dyn c (i+1)‖) (fun _ _ ↦ norm_nonneg _) w
      by_cases a : r ≤ 16 * ‖dyn c (j+1)‖
      · linarith only [dist_nonneg (x:=critical j c) (y:=critical n c),
          mul_le_mul_of_nonneg_left a u.le,mul_le_mul_of_nonneg_left o u.le]
      obtain ⟨k,l,v,e⟩ := jump_bounds s (n:=j) (by linarith)
      have q := dist_triangle (critical k c) (critical j c) (critical n c)
      have d : dist (critical k c) (critical j c) ≤ 16*A*‖dyn c (j+1)‖ :=
        e.trans (by linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (dyn c (j+1)))])
      by_cases g : dist (critical k c) (critical n c) ≤ r*A
      · have f : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (l.trans (Finset.mem_range.mp b.1)),g,v.trans (not_le.mp a).le⟩
        have z : insert j (D ∩ Finset.range (k+1)) ⊆ D ∩ Finset.range (j+1) :=
          Finset.insert_subset w (Finset.inter_subset_inter_left (Finset.range_mono (by omega)))
        have x := Finset.sum_le_sum_of_subset_of_nonneg z (f:=fun i ↦ ‖dyn c (i+1)‖)
          (fun _ _ _ ↦ norm_nonneg _)
        rw [Finset.sum_insert (by simp [show ¬j < k+1 by omega])] at x
        linarith only [ih k l f,d,q,mul_le_mul_of_nonneg_left x u.le]
      linarith only [g,d,q,mul_le_mul_of_nonneg_left o u.le]
  have j : n ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr n.lt_succ_self,
    by rw [dist_self]; exact mul_nonneg y u.le,p⟩
  have b := step n j
  rw [dist_self,zero_add,Finset.inter_eq_left.mpr (show D ⊆ Finset.range (n+1) from Finset.filter_subset _ _)] at b
  apply le_of_mul_le_mul_right _ u
  exact b.trans_eq (by unfold D; ring)

end
end MandelbrotArea.Periods.Renorm.Visits
