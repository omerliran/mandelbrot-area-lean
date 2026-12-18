module

public import MandelbrotArea.ExactVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Replacing a quadratic numerator by three free indices

There are (k + 1)(k + 2)/2 ordered triples of natural numbers
adding to k. The infinite series are nonnegative, so unfolding
the finite simplices preserves both the sum and summability.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open Finset

private theorem expand {f : ℕ × ℕ → ℝ} {s : ℝ} (p : 0 ≤ f)
    (h : HasSum (fun n ↦ ∑ u ∈ antidiagonal n, f u) s) : HasSum f s := by
  let e := HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  rw [← e.hasSum_iff]
  have b : HasSum (fun n ↦ ∑' u : antidiagonal n, (f ∘ e) ⟨n,u⟩) s := by
    refine h.congr_fun fun n ↦ ?_
    rw [tsum_fintype]
    conv_rhs => rw [← sum_finset_coe]
    rfl
  have u : Summable (f ∘ e) := (summable_sigma_of_nonneg (fun _ ↦ p _)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable,b.summable⟩
  exact u.hasSum_iff.mpr (u.tsum_sigma.trans b.tsum_eq)

private lemma triangle (n : ℕ) :
    ∑ z ∈ antidiagonal n, ((z.1:ℝ)+1) = ((2*(n:ℝ)+3)^2-1)/8 := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul,mul_one]
  have e := congrArg (fun k : ℕ ↦ (k:ℝ)) (sum_range_id_mul_two (n+1))
  simp only [Nat.add_sub_cancel] at e
  push_cast at e ⊢
  linarith

public abbrev Trio := (ℕ × ℕ) × ℕ

@[expose] public def size (u : Trio) := u.1.1+u.1.2+u.2

public theorem triples {f : ℕ → ℝ} {s : ℝ} (p : ∀ n, 0 ≤ f n)
    (h : HasSum (fun n : ℕ ↦ ((2*(n:ℝ)+3)^2-1)/8 * f n) s) :
    HasSum (fun u ↦ f (size u)) s := by
  let g (u : ℕ × ℕ) := ((u.1:ℝ)+1)*f (u.1+u.2)
  have a : HasSum g s := by
    refine expand (fun u ↦ mul_nonneg (by positivity) (p _)) (h.congr_fun ?_)
    intro n
    rw [← triangle,Finset.sum_mul]
    refine sum_congr rfl fun u hu ↦ ?_
    unfold g
    rw [mem_antidiagonal.mp hu]
  let r := Equiv.prodComm (ℕ × ℕ) ℕ
  rw [← r.symm.hasSum_iff]
  have v := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr a
  refine PolynomialGrid.nonneg_product (fun u ↦ p _) ?_
    (v.prod_fiberwise fun j ↦ (v.summable.prod_factor j).hasSum)
  intro j
  refine expand (fun u ↦ p _) (((v.summable.prod_factor j).hasSum).congr_fun ?_)
  intro n
  change ∑ z ∈ antidiagonal n, f (z.1+z.2+j) = ((n:ℝ)+1)*f (n+j)
  rw [sum_congr rfl (g := fun _ ↦ f (n+j)) (fun z hz ↦ by rw [mem_antidiagonal.mp hz]),
    sum_const,Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end
end MandelbrotArea.OrdinaryZeta
