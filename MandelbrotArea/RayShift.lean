module

public import MandelbrotArea.ThirdLattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A bilateral difference with zero sum

The reciprocal sequence is square summable. Its unit difference
is absolutely summable and telescopes on both half lines.
Arbitrary integral translations follow by addition.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.AlternatingZeta
noncomputable section


@[expose] public def recip (k : ℤ) := 1/ray k

public theorem norm_sq : HasSum (fun k ↦ (recip k)^2) (4*π^2/27) := by
  simpa only [recip,one_div,inv_pow] using square

public lemma unit : HasSum (fun k ↦ recip (k+1)-recip k) 0 := by
  let f := fun k ↦ recip (k+1)-recip k
  have shift : Summable (fun k ↦ (recip (k+1))^2) :=
    norm_sq.summable.comp_injective (i := fun k : ℤ ↦ k+1) (add_left_injective 1)
  have s : Summable f := by
    refine .of_norm_bounded ((shift.add norm_sq.summable).mul_left 2) (fun k ↦ ?_)
    have l : f k = -3*recip (k+1)*recip k := by
      have t := ray_ne k
      have j := ray_ne (k+1)
      simp only [f,recip]
      field_simp
      unfold ray
      push_cast
      ring
    rw [l,Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (recip (k+1) + recip k),
      sq_nonneg (recip (k+1) - recip k),sq_nonneg (recip k)]
  have vanish {g : ℕ → ℤ} (i : Injective g) :
      Tendsto (fun n ↦ recip (g n)) atTop (𝓝 0) := by
    have v := (norm_sq.summable.comp_injective i).tendsto_atTop_zero
    have q := v.sqrt
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [comp_def,Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using q
  have a : Injective (fun n : ℕ ↦ (n:ℤ)) := Nat.cast_injective
  have b : Injective (fun n : ℕ ↦ -(n:ℤ)) := neg_injective.comp a
  let v := fun n : ℕ ↦ recip n - recip (-n)
  have y : Tendsto v atTop (𝓝 0) := by
    simpa only [sub_zero,v] using (vanish a).sub (vanish b)
  have t := s.hasSum.nat_add_neg_add_one.tendsto_sum_nat
  have e (n : ℕ) : f n + f (-(n+1:ℤ)) = v (n+1)-v n := by
    simp only [v,f,Nat.cast_add,Nat.cast_one,show -((n:ℤ)+1)+1 = -n by ring]
    ring
  simp_rw [e,Finset.sum_range_sub,show v 0 = 0 by simp [v],sub_zero] at t
  have j := tendsto_nhds_unique t y
  rw [← j]
  exact s.hasSum

private lemma natural (n : ℕ) (t : ℤ) :
    HasSum (fun k ↦ recip (k+(t+n))-recip (k+t)) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (Equiv.addRight (t+n)).hasSum_iff.mpr unit
    rw [← add_zero (0:ℝ)]
    refine (h.add ih).congr_fun fun k ↦ ?_
    simp only [comp_apply,Equiv.coe_addRight,Nat.cast_succ,← add_assoc]
    ring

public theorem difference (t u : ℤ) :
    HasSum (fun k ↦ recip (k+t)-recip (k+u)) 0 := by
  rcases le_total u t with a|a
  · simpa only [show u+((t-u).toNat:ℤ)=t by omega] using natural (t-u).toNat u
  · simpa only [show t+((u-t).toNat:ℤ)=u by omega,neg_sub,neg_zero] using
      (natural (u-t).toNat t).neg

end
end MandelbrotArea.AlternatingZeta
