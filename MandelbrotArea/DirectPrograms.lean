module

public import MandelbrotArea.ScaleArithmetic
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Three integer programs for the endpoints

The required positive floor for the exterior coefficient sum follows
from its first nonconstant Laurent coefficient. The corresponding
interior floor uses just the main cardioid.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section

open ArithmeticTerm MeasureTheory Periods
open PositiveZeta (Z OnLattice)

@[expose] public def countIn (n : ℕ) := (Grid.selected n).card
@[expose] public def countOut (n : ℕ) := (Grid.escaped n).card

public theorem certified_in : Below countIn (volume.real attracting) := by
  have e : (fun n ↦ (Grid.inside n:ℝ)) = mass countIn :=
    funext fun n ↦ grid_mass_cast n _
  have l := Grid.inside_limit
  have h := Grid.inside_le
  rw [e,Grid.sum_area] at l
  exact ⟨l,fun n ↦ by rw [← e,attracting,← Grid.sum_area]; exact h n⟩

public theorem certified_out : Below countOut (36-volume.real M) := by
  have e : (fun n ↦ (Grid.outside n:ℝ)) = mass countOut :=
    funext fun n ↦ grid_mass_cast n _
  have l := Grid.outside_limit
  rw [e] at l
  exact ⟨l,fun n ↦ by rw [← e]; exact Grid.outside_le n⟩

public theorem in_lower : 1 ≤ volume.real attracting := by
  have d : Interior.cardioid ⊆ attracting := by
    rw [← layer_one]
    exact sdiff_subset.trans (subset_iUnion test 1)
  have y := measureReal_mono d (measure_ne_top_of_subset all_subset Interior.finite_M)
  rw [Interior.cardioid_area] at y
  linarith [Real.pi_gt_three]

public theorem first_coefficient : b 1 = (1/8) := by
  norm_num [b,Table.read,Table.entry,Table.build,Table.row,shift,
    show (1:ℕ).log2 = 0 by decide,show (2:ℕ).log2 = 1 by decide]

public theorem F_lower : 1/64 ≤ F 1 := by
  have t := weight_sum.le_tsum 1 (fun j _ ↦ weight_nn j)
  unfold F Damped.series
  simp only [one_pow,mul_one]
  apply le_trans _ t
  norm_num [weight,first_coefficient]

public theorem out_lower : 1 ≤ 36-volume.real M := by
  rw [area_endpoint]
  linarith [mul_le_mul_of_nonneg_left F_lower Real.pi_pos.le,Real.pi_lt_four,Real.pi_pos]

@[expose] public def countDouble (n : ℕ) := 2 * countIn n
@[expose] public def countF := byPi (reduce (fun n ↦ lowerPi n + countOut n) 36)

public theorem certified_double : Below countDouble (2 * volume.real attracting) := by
  have h := certified_in.times 2
  norm_num only [Nat.cast_ofNat] at h
  exact h

public theorem certified_F : Below countF (F 1) := by
  have e : 36 < π + (36-volume.real M) := by
    rw [area_endpoint]
    linarith [mul_pos Real.pi_pos (show 0 < F 1 by linarith [F_lower])]
  have t := ((Below.pi.add certified_out).subtract 36 (by norm_num; exact e)).divide
  have k : (π + (36-volume.real M) - (36:ℕ))/π = F 1 := by
    rw [area_endpoint,div_eq_iff Real.pi_pos.ne']
    push_cast
    ring
  rw [k] at t
  exact t

@[expose] public def programIn : MapsRows countIn := selected_rows
@[expose] public def programOut : MapsRows countOut := escaped_rows
@[expose] public def programDouble : MapsRows countDouble := multiply_map programIn 2
@[expose] public def programF : MapsRows countF :=
  divide_map (subtract_map (fun x ↦ (lower_map x).add (programOut x)) 36)

end
end MandelbrotArea.PureZeta
