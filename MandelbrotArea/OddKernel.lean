module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An orthogonality identity for odd reciprocal shifts

The symmetric pair of shifts by t and -t in the sequence of odd
reciprocals has a t-independent squared norm. The difference has
sum zero. This gives a rational summand detecting the zero of an
integer without poles anywhere on the lattice.
-/

open Filter Set Function Finset
open scoped Topology Real

namespace MandelbrotArea.OddKernel
noncomputable section

private def lower (t k : ℕ) : ℝ := 1/(2*k+1-2*t)
private def upper (t k : ℕ) : ℝ := 1/(2*(k:ℝ)+1+2*t)

private lemma odd : HasSum (fun k : ℕ ↦ 1/(2*(k:ℝ)+1)^2) (π^2/8) := by
  let f (n : ℕ) := 1/(n:ℝ)^2
  have he : HasSum (fun k ↦ f (2*k)) (π^2/6/4) := by
    refine (hasSum_zeta_two.div_const 4).congr_fun ?_
    intro k
    unfold f
    push_cast
    rw [mul_pow,div_div]
    ring_nf
  have ho : Summable (fun k ↦ f (2*k+1)) :=
    hasSum_zeta_two.summable.comp_injective (i := fun k ↦ 2*k+1) (by
      intro x y h
      dsimp at h
      omega)
  have h := (HasSum.even_add_odd (f := f) he ho.hasSum).unique hasSum_zeta_two
  have e : ∑' k, f (2*k+1) = π^2/8 := by linarith
  rw [← e]
  refine ho.hasSum.congr_fun fun k ↦ ?_
  simp [f]

private lemma left_shift (t k : ℕ) : lower (t+1) (k+1) = lower t k := by
  unfold lower
  push_cast
  ring

private lemma right_shift (t k : ℕ) : upper (t+1) k = upper t (k+1) := by
  unfold upper
  push_cast
  ring

private lemma initial (t : ℕ) : lower (t+1) 0 = -upper t 0 := by
  unfold lower upper
  push_cast
  rw [show (2:ℝ)*0+1-2*(t+1) = -(2*0+1+2*t) by ring,div_neg]

private lemma squares (t : ℕ) :
    HasSum (fun k ↦ (lower t k)^2 + (upper t k)^2) (π^2/4) := by
  induction t with
  | zero =>
    rw [show π^2/4=π^2/8+π^2/8 by ring]
    exact (odd.add odd).congr_fun (fun k ↦ by simp [lower,upper])
  | succ t h =>
    have sq : HasSum (fun k ↦ (upper t k)^2) (∑' k, (upper t k)^2) := by
      apply Summable.hasSum
      have o : Summable (fun k : ℕ ↦ 1/(2*(k:ℝ)+1)^2) := odd.summable
      refine ((summable_nat_add_iff t).mpr o).congr ?_
      intro k
      simp [upper]
      ring
    have ht := (hasSum_nat_add_iff' 2).mpr sq
    have hn := (h.sub sq).add ht
    rw [← hasSum_nat_add_iff' 1]
    rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,initial,right_shift,neg_sq]
    rw [Finset.sum_range_succ,Finset.sum_range_one] at hn
    convert hn using 1
    · ext k
      simp only [left_shift,right_shift]
      ring
    · ring

private lemma cancel (t : ℕ) :
    HasSum (fun k ↦ upper t k - upper t (k+2)) (upper t 0 + upper t 1) := by
  let f := fun k ↦ upper t k + upper t (k+1)
  have h : Tendsto (upper t) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ ↦ 1 / (2*(k:ℝ)+1+2*t)) atTop (𝓝 0)
    simp only [one_div]
    apply tendsto_inv_atTop_zero.comp
    refine tendsto_atTop_mono (f := fun k : ℕ ↦ (k:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro k
    linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) t]
  have l : Tendsto f atTop (𝓝 0) := by
    simpa only [add_zero,f,comp_apply] using h.add (h.comp (tendsto_add_atTop_nat 1))
  have p (k : ℕ) : 0 ≤ upper t k - upper t (k+2) := by
    unfold upper
    push_cast
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg p]
  have e (k : ℕ) : upper t k - upper t (k+2) = -(f (k+1) - f k) := by
    unfold f
    ring
  simp_rw [e,Finset.sum_neg_distrib,Finset.sum_range_sub]
  simpa using (l.sub (tendsto_const_nhds (x := f 0))).neg

private lemma differences (t : ℕ) : HasSum (fun k ↦ lower t k - upper t k) 0 := by
  induction t with
  | zero => simp [lower,upper]
  | succ t h =>
    rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,initial,right_shift]
    convert h.add (cancel t) using 1
    · ext k
      simp only [left_shift,right_shift]
      ring
    · ring

@[expose] public def kernel (t : ℤ) (k : ℕ) : ℝ :=
  1/((2*(k:ℝ)+1)^2 - 4*(t:ℝ)^2)

private lemma left_ne (t k : ℕ) : 2*(k:ℝ)+1-2*t ≠ 0 := by
  intro h
  have a : 2*k+1=2*t := by exact_mod_cast sub_eq_zero.mp h
  omega

public lemma denominator (t : ℤ) (k : ℕ) :
    (2*(k:ℝ)+1)^2 - 4*(t:ℝ)^2 ≠ 0 := by
  have e : (t:ℝ)^2=(t.natAbs:ℝ)^2 := by simp [sq_abs]
  rw [e,show (2*(k:ℝ)+1)^2 - 4*(t.natAbs:ℝ)^2 =
    (2*k+1-2*t.natAbs)*(2*k+1+2*t.natAbs) by ring]
  exact mul_ne_zero (left_ne _ _) (by positivity)

private lemma product (t : ℤ) (k : ℕ) :
    kernel t k = lower t.natAbs k * upper t.natAbs k := by
  rw [kernel,lower,upper,one_div_mul_one_div,
    show (t:ℝ)^2=(t.natAbs:ℝ)^2 by simp [sq_abs]]
  ring

public theorem evaluate (t : ℤ) :
    HasSum (kernel t) (if t=0 then π^2/8 else 0) := by
  split_ifs with e
  · subst t
    exact odd.congr_fun fun k ↦ by simp [kernel]
  · have p : (t.natAbs:ℝ) ≠ 0 := by simpa
    have d := (differences t.natAbs).div_const (4*t.natAbs:ℝ)
    rw [zero_div] at d
    refine d.congr_fun fun k ↦ ?_
    rw [product,lower,upper]
    have h := left_ne t.natAbs k
    field_simp
    ring

public theorem bound (t : ℤ) : (∑' k, ‖kernel t k‖) ≤ π^2/8 := by
  have h := (squares t.natAbs).div_const 2
  rw [show π^2/8 = π^2/4/2 by ring]
  refine ((evaluate t).summable.norm.tsum_le_tsum ?_ h.summable).trans_eq h.tsum_eq
  intro k
  rw [product,Real.norm_eq_abs,abs_mul]
  nlinarith [sq_nonneg (|lower t.natAbs k| - |upper t.natAbs k|),
    sq_abs (lower t.natAbs k),sq_abs (upper t.natAbs k)]



public theorem fourth : HasSum (fun k : ℕ ↦ 1/(2*(k:ℝ)+1)^4) (π^4/96) := by
  let f (n : ℕ) := 1/(n:ℝ)^4
  have he : HasSum (fun k ↦ f (2*k)) (π^4/90/16) := by
    refine (hasSum_zeta_four.div_const 16).congr_fun ?_
    intro k
    unfold f
    push_cast
    rw [mul_pow,div_div]
    ring_nf
  have ho : Summable (fun k ↦ f (2*k+1)) :=
    hasSum_zeta_four.summable.comp_injective (i := fun k ↦ 2*k+1) (by
      intro x y h
      dsimp at h
      omega)
  have h := (HasSum.even_add_odd (f := f) he ho.hasSum).unique hasSum_zeta_four
  have e : ∑' k, f (2*k+1) = π^4/96 := by linarith
  rw [← e]
  exact ho.hasSum.congr_fun fun k ↦ by simp [f]

/-- The second power has an elementary sum even off the zero locus. -/
public theorem power_two (t : ℤ) :
    HasSum (fun k ↦ (kernel t k)^2) (if t=0 then π^4/96 else π^2/(64*(t:ℝ)^2)) := by
  split_ifs with e
  · subst t
    exact fourth.congr_fun (fun k ↦ by simp [kernel,← pow_mul])
  have l := evaluate t
  simp only [e,↓reduceIte] at l
  have b := ((squares t.natAbs).sub (l.mul_left 2)).div_const (16*(t.natAbs:ℝ)^2)
  have u : (t.natAbs:ℝ) ≠ 0 := by simpa
  have d : (t:ℝ)^2=(t.natAbs:ℝ)^2 := by simp [sq_abs]
  rw [d,show π^2/(64*(t.natAbs:ℝ)^2) =
    (π^2/4 - 2*0)/(16*(t.natAbs:ℝ)^2) by ring]
  refine b.congr_fun fun k ↦ ?_
  rw [product,lower,upper]
  have v := left_ne t.natAbs k
  field_simp
  ring

end
end MandelbrotArea.OddKernel
