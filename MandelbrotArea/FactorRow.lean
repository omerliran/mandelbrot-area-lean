module

public import MandelbrotArea.ProductKernels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A product of pairs of odd factors for each test
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors
noncomputable section

open OddKernel
variable {ι : Type} [Fintype ι] {r : ℕ}

@[expose] public def batch (r : ℕ) (d : ι → ℤ) (k : ι → Fin (2*r) → ℕ) : ℝ :=
  ∏ j, ∏ i, kernel (d j) (k j i)

@[expose] public def scale (r n : ℕ) : ℝ := ((π^2/8)^(2*r))^n

public lemma scale_pos (r n : ℕ) : 0 < scale r n := by unfold scale; positivity

open Classical in
set_option maxHeartbeats 1250000 in
public theorem batch_sum (p : 0 < r) (d : ι → ℤ) :
    HasSum (batch r d) (if (∀ i, d i = 0) then scale r (Fintype.card ι) else 0) := by
  have h := independent ι (κ:=Fin (2*r) → ℕ) (f:=fun j k ↦ ∏ i : Fin (2*r), kernel (d j) (k i))
    (a:=fun j ↦ (if d j=0 then π^2/8 else 0)^(2*r))
    (fun j ↦ repeat_sum (evaluate (d j)) (2*r))
  unfold batch
  convert h using 1
  split_ifs with e
  · simp [e,scale]
  · push Not at e
    obtain ⟨i,e⟩ := e
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [ite_eq_right e,zero_pow (by omega : 2*r ≠ 0)])).symm

@[expose] public def size (d : ι → ℤ) : ℕ := ∏ i, ((d i).natAbs + 1)

public lemma size_pos (d : ι → ℤ) : 0 < size d :=
  Finset.prod_pos (fun _ _ ↦ Nat.succ_pos _)

public lemma rank (d : ι → ℤ) (i : ι) : (d i).natAbs + 1 ≤ size d :=
  Finset.single_le_prod (f:=fun i ↦ (d i).natAbs + 1)
    (fun _ _ ↦ by omega) (Finset.mem_univ i)

set_option maxHeartbeats 1250000 in
public theorem batch_mass (r : ℕ) (d : ι → ℤ) :
    HasSum (fun k ↦ ‖batch r d k‖) (∏ j, mass (d j)^(2*r)) := by
  have h (j : ι) := repeat_sum (show HasSum (fun n ↦ ‖kernel (d j) n‖) (mass (d j)) from
    (evaluate _).summable.norm.hasSum) (2*r)
  refine (independent ι (κ:=Fin (2*r) → ℕ) (f:=fun j k ↦ ∏ i : Fin (2*r), ‖kernel (d j) (k i)‖)
    (a:=fun j ↦ mass (d j)^(2*r)) h).congr_fun (fun k ↦ ?_)
  simp only [batch,norm_prod]

public theorem cost_bound (r : ℕ) (d : ι → ℤ) :
    (∑' k, ‖batch r d k‖) * (size d:ℝ)^r ≤ (cap^r)^(Fintype.card ι) := by
  rw [(batch_mass r d).tsum_eq,size,Nat.cast_prod,← Finset.prod_pow,
    ← Finset.prod_mul_distrib,← Finset.card_univ,← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg
    (pow_nonneg (mass_nonneg _) _) (by positivity)) (fun i _ ↦ ?_)
  rw [pow_mul,← mul_pow,Nat.cast_add,Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) (decay _) _

end
end MandelbrotArea.Factors
