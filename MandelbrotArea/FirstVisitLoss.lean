module

public import MandelbrotArea.ComplexDivergence
public import MandelbrotArea.FiniteEscape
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
# A lower bound when a new record is set

A disk in the target missing all earlier critical values lifts to
a univalent disk through c. If the dynamical derivative were too
small, the return would preserve a whole ball about the critical value.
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

public lemma no_trap_at (a : c ∈ M) (h : z ∈ frontier (body c)) (p : 0 < R) (d : 0 < n)
    (l : MapsTo ((quad c)^[n]) (closedBall z R) (closedBall z R)) : False := by
  obtain ⟨x,k,v⟩ := (isCompact_closedBall z R).exists_isMinOn
    ⟨z,mem_closedBall_self p.le⟩ (value_cont c).continuousOn
  have w := v (l k)
  change value c x ≤ value c (point c x n) at w
  rw [value_iter] at w
  have e : value c x = 1 := by
    apply (value_le _ _).eq_of_not_lt
    intro b
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
    rw [show (2:ℕ)^(m+1) = (2^(m+1)-1)+1 from
      (Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))).symm,pow_succ] at w
    have t : 0 < (2:ℕ)^(m+1)-1 := Nat.sub_pos_of_lt
      (one_lt_pow₀ (by decide) (Nat.succ_ne_zero _))
    exact (mul_lt_of_lt_one_left (value_pos c x) (pow_lt_one₀
      (value_pos c x).le b t.ne')).not_ge w
  apply h.2
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds z p)
    fun y m ↦ (body_iff a).mpr ((value_le _ _).antisymm (e ▸ v m)))

public lemma no_trap (a : c ∈ M) (h : c ∈ frontier (body c)) (p : 0 < R) (d : 0 < n)
    (l : MapsTo ((quad c)^[n]) (closedBall c R) (closedBall c R)) : False :=
  no_trap_at a h p d l

public lemma record_loss (a : c ∈ M) (h : c ∈ frontier (body c)) (p : 0 < R)
    (f : clearance c n R) :
    R - ‖critical n c‖ ≤ 4*R^2*‖dyn c n‖ := by
  by_contra! t
  have d : 0 < R-‖critical n c‖ := lt_of_le_of_lt (by positivity) t
  obtain ⟨g,u⟩ := Clear.lift d (fun i m ↦
    (sub_le_sub (f _ m) le_rfl).trans (norm_sub_norm_le _ _))
  have j := congrArg norm u.slope
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg d.le] at j
  have b : R^2 < ‖deriv g 0‖/4 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c n))
    linarith
  apply no_trap a h (sq_pos_of_pos p) (Nat.succ_pos n)
  intro x m
  have k := koebe_quarter u.ana u.injective
  rw [u.mark] at k
  obtain ⟨z,l,rfl⟩ := k (closedBall_subset_ball b m)
  have s := mul_lt_of_lt_one_right d (mem_ball_zero_iff.mp l)
  have e : ‖(quad c)^[n] (g z)‖ ≤ R := by
    rw [u.solves _ l,Clear.target]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg d.le]
    linarith
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) e 2

end
end MandelbrotArea.Periods.Renorm.Visits
