module

public import MandelbrotArea.HankelPolynomials
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Independence of every finite list of rows even after deleting columns

A vanishing tail of a row combination would propagate the associated state
polynomial by rotation. Its values at all resonant phases tend to zero, so
it would vanish identically.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


open Polynomial

@[expose] public def packet (x : ℕ → ℝ) (n j : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range n, Polynomial.C (x i:ℂ) * rotation (i+j+1)

public lemma packet_step (x : ℕ → ℝ) (n j : ℕ) :
    packet x n (j+1) = X * (packet x n j + Polynomial.C (output x n j:ℂ)) := by
  rw [packet,packet,output,Complex.ofReal_sum,map_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.add_assoc i j 1,rotation,Complex.ofReal_mul,map_mul,hankel]
  ring

public theorem packet_decay (x : ℕ → ℝ) (n : ℕ) (w : Phase) {q : ℕ} (p : w.val^q = -1) :
    Tendsto (fun j ↦ (packet x n j).eval w.val) atTop (𝓝 0) := by
  have a (i : ℕ) (_ : i ∈ Finset.range n) :
      Tendsto (fun j ↦ (x i:ℂ) * (rotation (i+j+1)).eval w.val) atTop (𝓝 0) := by
    simpa only [mul_zero,add_comm i,add_assoc] using
      (((tendsto_add_atTop_iff_nat (i+1)).mpr (rotation_decay w p)).const_mul (x i:ℂ))
  simpa only [Finset.sum_const_zero,packet,eval_finsetSum,eval_mul,eval_C] using
    tendsto_finsetSum (Finset.range n) a

public lemma tail_packet {x : ℕ → ℝ} (h : ∀ j, m ≤ j → output x n j = 0) :
    packet x n m = 0 := by
  apply vanishing
  intro w q p
  have v (l : ℕ) : ‖(packet x n (l+m)).eval w.val‖ = ‖(packet x n m).eval w.val‖ := by
    induction l with
    | zero => rw [zero_add]
    | succ l ih =>
      rw [Nat.succ_add,packet_step,h _ (by omega),Complex.ofReal_zero,map_zero,add_zero,
        eval_mul,eval_X,norm_mul,w.property,one_mul,ih]
  have t := ((tendsto_add_atTop_iff_nat m).mpr (packet_decay x n w p)).norm
  rw [norm_zero] at t
  exact norm_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall fun l ↦ (v l).symm)) t)

public lemma packet_unique {x : ℕ → ℝ} (h : packet x n m = 0) : ∀ i < n, x i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := congrArg (fun P : Polynomial ℂ ↦ P.coeff (n+m+1)) h
    simp only [packet,Polynomial.coeff_add,finsetSum_coeff,coeff_C_mul,coeff_zero,Finset.sum_range_succ,
      rotation_top (Nat.succ_pos (n+m)),mul_one] at u
    have s : (∑ i ∈ Finset.range n, (x i:ℂ) * (rotation (i+m+1)).coeff (n+m+1)) = 0 := by
      exact Finset.sum_eq_zero fun i l ↦ by
        rw [rotation_coeff (by have := Finset.mem_range.mp l; omega),mul_zero]
    rw [s,zero_add,Complex.ofReal_eq_zero] at u
    rw [packet,Finset.sum_range_succ,u,Complex.ofReal_zero,map_zero,zero_mul,add_zero] at h
    intro i b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|d
    · exact u
    exact ih h i d

public theorem row_independence {x : ℕ → ℝ} (p : ∃ i < n, x i ≠ 0) (m : ℕ) :
    ∃ j ≥ m, output x n j ≠ 0 := by
  by_contra! e
  obtain ⟨i,l,d⟩ := p
  exact d (packet_unique (tail_packet e) i l)

public theorem strict_compression {x : ℕ → ℝ} (p : ∃ i < n, x i ≠ 0) (m : ℕ) :
    (∑ j ∈ Finset.range m, output x n j ^ 2) <
      scale^2 * ∑ i ∈ Finset.range n, (x i)^2 := by
  obtain ⟨j,u,v⟩ := row_independence p m
  have e := (output_sum x n).summable.sum_le_tsum (insert j (Finset.range m))
    (fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_insert (by simpa using u),(output_sum x n).tsum_eq] at e
  exact (lt_add_of_pos_left _ (sq_pos_of_ne_zero v)).trans_le (e.trans (square_bound x n))

end
end MandelbrotArea.Periods.Resolvent
