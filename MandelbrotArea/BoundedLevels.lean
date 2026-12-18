module

public import MandelbrotArea.NearRepeat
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bounded orbits and the two-to-one property on a level

No separation between translates is used in the fiber calculation.
In particular the conclusion applies even if a fixed point belongs
to more than one translate.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Tip
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P K U V : Set ℂ}

open Expansion

@[expose] public def bounded (c x : ℂ) := ∀ n, ‖point c x n‖ ≤ 2

public lemma bounded.advance (h : bounded c x) (i : ℕ) : bounded c (point c x i) := by
  intro j
  rw [point,point,← iterate_add_apply]
  exact h _

public lemma bounded_of (h : c ∈ M) (b : ∀ n, ‖point c x n‖ ≤ B) : bounded c x := by
  intro n
  by_contra! a
  let d := ‖point c x n‖-1
  have v : 1 < d := by unfold d; linarith
  have t (k : ℕ) : d^k * ‖point c x n‖ ≤ ‖point c x (n+k)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have p := (one_le_pow₀ v.le : 1 ≤ d^k)
      have l : ‖point c x n‖ ≤ ‖point c x (n+k)‖ :=
        (le_mul_of_one_le_left (norm_nonneg _) p).trans ih
      rw [pow_succ',mul_assoc,← Nat.add_assoc,point_step,quad]
      refine (mul_le_mul_of_nonneg_left ih (one_pos.trans v).le).trans ?_
      have u := norm_sub_norm_le (point c x (n+k)^2) (-c)
      rw [norm_pow,norm_neg,sub_neg_eq_add] at u
      unfold d
      nlinarith [show ‖c‖ ≤ 2 from critical_bound h 0]
  obtain ⟨k,u⟩ := pow_unbounded_of_one_lt (B/‖point c x n‖) v
  exact (div_lt_iff₀ (by linarith : 0 < ‖point c x n‖) |>.mp u).not_ge
    ((t k).trans (b _))

public lemma level_bound (h : Level c q U V) (m : x ∈ filled ((quad c)^[q]) U) :
    bounded c x := by
  obtain ⟨B,b⟩ := orbit_bound (c:=c) h.pos h.restriction.relatively_compact
  have k : c ∈ M := ⟨B,b 0 (fun i ↦ subset_closure (h.critical i))⟩
  exact bounded_of k (b x (fun i ↦ subset_closure (m i)))

public lemma fiber (h : Level c q U V) (a : x ∈ U) (b : y ∈ U)
    (e : point c x q = point c y q) : quad c x = quad c y := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  obtain ⟨φ,ψ,t⟩ := h.restriction.charts
  obtain ⟨z,v,rfl⟩ := t.source.bij.surjOn a
  obtain ⟨w,l,rfl⟩ := t.source.bij.surjOn b
  unfold point at e
  rw [t.equation z v,t.equation w l] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (t.target.bij.injOn (disk_square v)
    (disk_square l) e) with rfl|rfl
  · rfl
  · exact t.symmetry l

public theorem landing (h : Level c q U V) (a : x ∈ filled ((quad c)^[q]) U)
    (l : i ≤ q) (e : point c x i = z) (f : quad c z = z) : ‖x‖ = ‖z‖ := by
  have p : point c x q = z := by
    unfold point at e ⊢
    rw [← Nat.sub_add_cancel l,iterate_add_apply,e,iterate_fixed f]
  have m : z ∈ filled ((quad c)^[q]) U := p ▸
    (show point c x q ∈ filled ((quad c)^[q]) U from Level.advance a)
  have g := fiber h (a 0) (m 0) (p.trans (iterate_fixed f q).symm)
  rw [quad,quad,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at g
  rcases g with rfl|rfl <;> simp

end
end MandelbrotArea.Periods.Renorm.Tip
