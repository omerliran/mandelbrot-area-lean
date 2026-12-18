module

public import MandelbrotArea.DistortionProduct
public import MandelbrotArea.PeriodicTree
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Full preimage product and size before the first critical return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Renorm.Visits
variable {G : ℂ → ℂ} {R : ℝ} {H : ↑components} {E : Finset ℂ}

open Schottky

open LocalSize
variable {δ : ℝ}

variable {J : ℝ} {α : Type*}

open Susceptibility


public lemma lift_disjoint (a : ℂ) (m : ℕ) :
    (tree a m : Set ℂ).PairwiseDisjoint (lifts a) := by
  intro x _ y _ b
  exact Finset.disjoint_left.mpr fun z u v ↦ b ((lifted.mp u).symm.trans (lifted.mp v))

public lemma tree_points (v : FirstHit a n) (w : m < n) (h : x ∈ tree a m) :
    Complex.sqrt (x-a) ≠ -Complex.sqrt (x-a) := by
  intro e
  have d : Complex.sqrt (x-a) = 0 := by linear_combination e/2
  have t : Complex.sqrt (x-a)^2 = x-a := by rw [Complex.sqrt,Complex.cpow_ofNat_inv_pow]
  rw [d,zero_pow (by decide : 2 ≠ 0)] at t
  have r := (at_zero a x m).mp h
  rw [sub_eq_zero.mp t.symm,← critical_eq] at r
  exact v.earlier _ w r

public theorem tree_count (v : FirstHit a n) (l : m ≤ n) :
    (tree a m).card = 2^m := by
  induction m with
  | zero => simp [tree]
  | succ m ih =>
    rw [tree,Finset.card_biUnion (lift_disjoint a m)]
    have h (x) (t : x ∈ tree a m) : (lifts a x).card = 2 := by
      simp [lifts,tree_points v l t]
    rw [Finset.sum_congr rfl h,Finset.sum_const,ih (by omega),smul_eq_mul,pow_succ]

public theorem tree_product (v : FirstHit a n) (l : m ≤ n) (x : ℂ) :
    ∏ z ∈ tree a m, (x-z) = (quad a)^[m] x := by
  induction m generalizing x with
  | zero => simp [tree]
  | succ m ih =>
    have h (z) (t : z ∈ tree a m) : ∏ y ∈ lifts a z, (x-y) = quad a x-z := by
      rw [lifts,Finset.prod_pair (tree_points v l t),sub_neg_eq_add,mul_comm,← sq_sub_sq,
        Complex.sqrt,Complex.cpow_ofNat_inv_pow,quad]
      ring
    rw [tree,Finset.prod_biUnion (lift_disjoint a m),Finset.prod_congr rfl h,
      ih (by omega),iterate_succ_apply]

public lemma tree_norm (v : FirstHit a n) (l : m < n) :
    ∏ z ∈ tree a (m+1), ‖z‖ = ‖critical m a‖ := by
  have h := congrArg norm (tree_product v l 0)
  simpa only [norm_prod,zero_sub,norm_neg,zero_start] using h

open scoped Classical in
@[expose] public def forest (a : ℂ) (m : ℕ) : Finset ℂ :=
  (Finset.range m).biUnion fun i ↦ tree a (i+1)

public lemma forest_iff : z ∈ forest a m ↔ ∃ i, 0 < i ∧ i ≤ m ∧ (quad a)^[i] z = 0 := by
  classical
  simp only [forest,Finset.mem_biUnion,Finset.mem_range,at_zero]
  constructor
  · rintro ⟨i,d,t⟩
    exact ⟨_,Nat.succ_pos i,d,t⟩
  rintro ⟨_|i,p,l,t⟩
  · omega
  exact ⟨i,l,t⟩

public lemma forest_step (a : ℂ) (m : ℕ) :
    forest a (m+1) = tree a (m+1) ∪ forest a m := by
  classical
  rw [forest,Finset.range_add_one,Finset.biUnion_insert,forest]

public lemma next_disjoint (v : FirstHit a n) (l : m < n) :
    Disjoint (tree a (m+1)) (forest a m) := by
  rw [Finset.disjoint_left]
  intro z u h
  obtain ⟨i,_,q,b⟩ := forest_iff.mp h
  have k := (at_zero _ _ _).mp u
  rw [show m+1 = (m-i+1)+i by omega,iterate_add_apply,b,zero_start] at k
  exact v.earlier _ (by omega) k

public theorem forest_norm (v : FirstHit a n) (l : m ≤ n) :
    2^m * ∏ z ∈ forest a m, ‖z‖ = ‖dyn a m‖ := by
  induction m with
  | zero => simp [forest,dyn,orbit]
  | succ m ih =>
    rw [forest_step,Finset.prod_union (next_disjoint v l),tree_norm v l,
      dyn_succ,norm_mul,norm_mul,Complex.norm_ofNat,← ih (by omega),pow_succ]
    ring

public theorem forest_count (v : FirstHit a n) (l : m ≤ n) :
    (forest a m).card + 2 = 2^(m+1) := by
  induction m with
  | zero => simp [forest]
  | succ m ih =>
    rw [forest_step,Finset.card_union_of_disjoint (next_disjoint v l),tree_count v l,
      add_assoc,ih (by omega),pow_succ _ (m+1)]
    omega

end
end MandelbrotArea.Periods.Distortion
