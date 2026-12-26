module

public import MandelbrotArea.WideBandBasic
import Mathlib.Tactic.Linarith

/-!
# Open radial bounds beyond the closed buffered interval
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx}

public theorem Passage.wide_open (E : Passage S) : IsOpen {x | E.wide x} := by
  have h : Continuous (fun x : ℝ ↦ Real.exp (π*x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id')
  exact (isOpen_lt continuous_const h).inter (isOpen_lt (continuous_const.mul h) continuous_const)

/-- The strict factor between exponential radii one unit apart
keeps both endpoints inside the larger interval. -/
public theorem Passage.wide_closed (E : Passage S) :
    Icc (E.lo+1) (E.hi-1) ⊆ {x | E.wide x} := by
  have four : 4 < Real.exp π := by
    linarith only [Real.pi_gt_three,Real.add_one_le_exp π]
  have step (r t : ℝ) (h : r+1 ≤ t) : 4*Real.exp (π*r) < Real.exp (π*t) := by
    apply (mul_lt_mul_of_pos_right four (Real.exp_pos (π*r))).trans_le
    rw [← Real.exp_add,Real.exp_le_exp,add_comm]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h Real.pi_pos.le
  intro x m
  change E.wide x
  rw [wide,← exp_abscissa E.data.near_pos,← exp_abscissa E.data.far_pos]
  exact ⟨step E.lo x m.1,step x E.hi (le_sub_iff_add_le.mp m.2)⟩

public theorem Passage.padded_open (E : Passage S) : IsOpen E.padded :=
  (band_open 1).inter (E.wide_open.preimage Complex.continuous_re)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
