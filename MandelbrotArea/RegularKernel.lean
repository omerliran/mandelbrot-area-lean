module

public import MandelbrotArea.OddDisplacements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A difference of two positive polynomial reciprocals

Both polynomials are strictly positive even at real inputs.
Each individual sum is bounded independently of the translation.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section


open Finset

@[expose] public def even (x : ℝ) := 1/(x^2+1)
@[expose] public def odd (x : ℝ) := x/(x^2+1)

@[expose] public def row (t : ℤ) (k : ℕ) : ℝ :=
  1/(((2*(t:ℝ))^2+1)*((point k)^2+1))

@[expose] public def cross (t : ℤ) (k : ℕ) : ℝ :=
  1/(((point k-2*t)^2+1)*((point k+2*t)^2+1))

public lemma even_sum : Summable (fun k ↦ even (point k)) := by
  have s := (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  refine s.of_nonneg_of_le (by intro i; unfold even; positivity) fun i ↦ ?_
  simp only [even,point,Nat.cast_add,Nat.cast_one]
  exact one_div_le_one_div_of_le (by positivity)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) i])

public lemma odd_zero : Tendsto (fun k ↦ odd (point k)) atTop (𝓝 0) := by
  have t : Tendsto (fun k : ℕ ↦ 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun _ : ℕ ↦ le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num) :
        (fun k : ℕ ↦ (k:ℝ)) ≤ fun k : ℕ ↦ (k:ℝ)+1) tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun k ↦ by unfold odd point; positivity) ?_ t
  intro k
  rw [odd,point,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

public theorem pair_even (t : ℕ) :
    HasSum (paired even 1 t) (2*∑' k, even (point k)) := by
  have b := both (f:=even) (e:=1) (by simp [even]) even_sum.tendsto_atTop_zero
    (L:=2*∑' k, even (point k)) ?_ t
  · exact (hasSum_iff_tendsto_nat_of_nonneg
      (fun k ↦ by unfold paired even; positivity) _).mpr b
  · have p := (even_sum.hasSum.mul_left 2).tendsto_sum_nat
    simpa [paired,two_mul] using p

public theorem pair_odd (t : ℕ) :
    Tendsto (fun n ↦ ∑ k ∈ range n, paired odd (-1) t k) atTop (𝓝 0) :=
  both (by simp [odd,neg_div]) odd_zero (by simp [paired]) t

public theorem row_cost (t : ℤ) (k : ℕ) : 0 ≤ row t k ∧ row t k ≤ even (point k) := by
  refine ⟨by unfold row; positivity,one_div_le_one_div_of_le (by positivity) ?_⟩
  exact le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg (2*(t:ℝ))])

public theorem cross_cost (t : ℤ) (k : ℕ) : 0 ≤ cross t k ∧ cross t k ≤ even (point k) := by
  refine ⟨by unfold cross; positivity,one_div_le_one_div_of_le (by positivity) ?_⟩
  have d : 0 ≤ point k := by unfold point; positivity
  rcases le_total 0 (t:ℝ) with e|e
  · exact le_trans (add_le_add (pow_le_pow_left₀ d (by linarith : point k ≤ point k+2*t) 2) le_rfl)
      (le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg (point k-2*t)]))
  · exact le_trans (add_le_add (pow_le_pow_left₀ d (by linarith : point k ≤ point k-2*t) 2) le_rfl)
      (le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (point k+2*t)]))

end
end MandelbrotArea.PositiveZeta
