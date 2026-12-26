module

public import MandelbrotArea.DiskSystemCoords
public import MandelbrotArea.DiskSystemThick
public import MandelbrotArea.DiskSystemUniform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Uniform diameter in target coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- The depth of a layer and the return period may both vary. Two
target coordinates in any positive layer up to n-1 remain apart. -/
public theorem coords_thick (b : Sizes) : ∃ a : ℝ, 0 < a ∧
    ∀ {m n j : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ}, Weak b m n x ψ φ → Slice b s →
      0 < j → j < n → ∃ z ∈ coords m x ψ φ s j, ∃ u ∈ coords m x ψ φ s j, a ≤ dist z u := by
  obtain ⟨d,pos,thick⟩ := layer_thick b
  obtain ⟨C,lo,un⟩ := disk_uniform _ (pow_pos b.inner 2) b.small
  have a := mul_pos (zero_lt_one.trans_le lo) (mul_pos (show (0:ℝ) < 2 by norm_num) b.pos)
  refine ⟨d/(C*(2*b.L)),div_pos pos a,?_⟩
  intro m n j x ψ φ s h w p q
  obtain ⟨z,hz,far⟩ := thick h w q
  have zero : (0:ℂ) ∈ layer m x ψ φ s j := by
    simpa only [mark_zero,eval_zero] using
      (interior_subset (h.layer_mark w (i := 0) (j := j) (by omega)))
  rw [← h.coords_image w j] at hz zero
  obtain ⟨u,t,rfl⟩ := hz
  obtain ⟨v,r,o⟩ := zero
  refine ⟨u,t,v,r,(div_le_iff₀' a).mpr ?_⟩
  have e := (un h.base.target u (h.coords_small p t) v (h.coords_small p r)).1
  rw [o,dist_zero_right] at e
  exact (far.trans e).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.target_upper (zero_le_one.trans lo)) dist_nonneg)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
