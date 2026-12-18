module

public import MandelbrotArea.CircleRecursion
public import MandelbrotArea.DiagonalMoments
public import MandelbrotArea.Obstruction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Divisors
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unweighted scaled radial sum from a quadratic energy

The input table contains no zero-frequency data. Its entries are divisorial
sums of the finite algebraic period blocks, with the same factor π in all
entries.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


@[expose] public def distribution : Distribution where
  weight w := atom w
  nonneg w := tsum_nonneg fun q ↦ share_nonneg q w
  finite := by
    have t : Summable atom := share_summable.prod_symm.prod
    exact t.subtype (fun w ↦ ‖w‖ = 1)

public theorem mass_exact : distribution.mass = volume.real attracting := by
  change (∑' w : Phase, atom w) = _
  rw [tsum_subtype_eq_of_support_subset atom_support,atom_total,attracting,Grid.sum_area]

public lemma mass_gap : distribution.mass < π := by
  rw [mass_exact]
  apply lt_of_le_of_lt (measureReal_mono all_subset Interior.finite_M)
  simpa [factor_eq] using factor_strict 0

public theorem frequency (k : ℕ) : distribution.coefficient k = moment k := by
  change -2 * ∑' w : Phase, w.val^k * (atom w:ℂ) = _
  rw [← tsum_mul_left,moment]
  apply tsum_congr
  intro w
  rw [scaledRadial_eq w.property]
  ring

/-- The zero entry is an empty sum. Only positive indices are read. -/
@[expose] public def table (n : ℕ) : ℝ :=
  (-2*(π:ℂ)*∑ q ∈ n.divisors, if 2*q ∣ n then Diagonal.block q else -Diagonal.block q).re

public theorem table_correct {j : ℕ} (p : 0 < j) : distribution.coefficient j = (table j:ℂ) := by
  rw [frequency,table,← Diagonal.positive_moment p,moment_formula]
  simp [Complex.mul_re]

public lemma table_one : table 1 = 3*π/4 := by
  have t := table_correct one_pos
  rw [frequency,moment_one] at t
  exact_mod_cast t.symm

@[expose] public def sequence (n : ℕ) : ℝ := response π table n

public lemma first : sequence 1 = 3/4 := by
  rw [sequence,response_step]
  simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.sub_zero,table_one,
    show response π table 0 = 1 by rw [response],mul_one]
  field_simp

public theorem signal : Impulse distribution π (fun n ↦ (sequence n:ℂ)) :=
  response_impulse mass_gap (fun _ p ↦ table_correct p)

@[expose] public def total := ∑' n, (sequence n)^2

public theorem total_sum : HasSum (fun n ↦ (sequence n)^2) (π/(π-volume.real attracting)) := by
  rw [← mass_exact]
  exact real_energy signal

public lemma total_pos : 0 < total := by
  rw [total,total_sum.tsum_eq,← mass_exact]
  exact div_pos Real.pi_pos (sub_pos.mpr mass_gap)

public theorem components_area : volume.real attracting = π * (1 - total⁻¹) := by
  rw [total,total_sum.tsum_eq,inv_div]
  field_simp
  ring

public theorem radial_sum :
    (∑' w : Phase, scaledRadial w) = ((2*π*(total⁻¹-1):ℝ):ℂ) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e,components_area]
  push_cast
  ring

public theorem exceptional_difference :
    volume.real M - volume.real attracting = π * (total⁻¹ - F 1) := by
  rw [components_area,area_endpoint]
  ring

end
end MandelbrotArea.Periods.Resolvent
