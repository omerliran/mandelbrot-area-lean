module

public import MandelbrotArea.HankelSquare
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cubic identity for the matrix determined by positive moments

Shifting either index in the product gives the same matrix entry. The first
row then suffices to evaluate every entry, including the normalization.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


public lemma cube_top (j : ℕ) :
    HasSum (fun n ↦ square 0 n * hankel n j) (scale^2 * hankel 0 j) := by
  apply (hasSum_nat_add_iff' 1).mp
  have t := (square_sum 0 (j+1)).mul_left (scale-1)
  rw [square_edge (by omega)] at t
  rw [Finset.range_one,Finset.sum_singleton,square_zero]
  have r : scale^2 * hankel 0 j - (2*scale-1)*hankel 0 j =
      (scale-1)*((scale-1)*sequence (j+1)) := by
    rw [hankel,zero_add]
    ring
  rw [r]
  exact t.congr_fun fun m ↦ by rw [square_edge (by omega)]; simp only [hankel]; ring_nf

public theorem cube_sum (i j : ℕ) :
    HasSum (fun n ↦ square i n * hankel n j) (scale^2 * hankel i j) := by
  induction i generalizing j with
  | zero => exact cube_top j
  | succ i ih =>
    apply (hasSum_nat_add_iff' 1).mp
    have t := (ih (j+1)).sub ((square_sum 0 (j+1)).mul_left (sequence (i+1)))
    rw [square_edge (by omega)] at t
    rw [Finset.range_one,Finset.sum_singleton,square_symm _ 0,square_edge (by omega)]
    have r : scale^2 * hankel (i+1) j - (scale-1)*sequence (i+1)*hankel 0 j =
        scale^2 * hankel i (j+1) - sequence (i+1)*((scale-1)*sequence (j+1)) := by
      simp only [hankel]
      ring_nf
    rw [r]
    exact t.congr_fun fun m ↦ by
      rw [square_step]
      simp only [hankel]
      ring_nf

@[expose] public def cube (i j : ℕ) : ℝ := ∑' n, square i n * hankel n j

public theorem cubic (i j : ℕ) : cube i j = scale^2 * hankel i j :=
  (cube_sum i j).tsum_eq

public theorem scale_of_entry : scale = Real.sqrt (4*cube 0 0/3) := by
  rw [cubic,hankel,zero_add,first,show 4*(scale^2*(3/4))/3 = scale^2 by ring,
    Real.sqrt_sq scale_pos.le]

public theorem radial_scale :
    (∑' w : Phase, scaledRadial w) = ((π*(scale⁻¹-2):ℝ):ℂ) := by
  rw [radial_sum,scale,inv_div]
  congr 1
  rw [div_eq_mul_inv]
  ring

public theorem radial_cube :
    (∑' w : Phase, scaledRadial w) =
      ((π * ((Real.sqrt (4*cube 0 0/3))⁻¹ - 2):ℝ):ℂ) := by
  rw [← scale_of_entry,radial_scale]

end
end MandelbrotArea.Periods.Resolvent
