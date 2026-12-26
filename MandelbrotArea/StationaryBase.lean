module

public import MandelbrotArea.StationaryDefectDisk
public import MandelbrotArea.StationaryKey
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

/-!
# Rescaling the displacement at a single point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus

/-- Displacement of the normalized return before division by the
multiplier excess. -/
public abbrev displ (S : Focus) (x : ℂ) := S.Hret x - x
public abbrev φ (S : Focus) := relative S.q S.Hret
public abbrev τ (S : Focus) := S.μ - 1

/-- The common size of the two quantities propagated on regular disks. -/
@[expose] public def size (S : Focus) (x : ℂ) := ‖S.displ x‖ + ‖S.φ x‖

/-- We fix a single regular point a. No choice of a maximizing point
on a circle, or control of the displacement rate, is needed. -/
@[expose] public def scale (S : Focus) (a : ℂ) := ‖S.τ‖ + S.size a

public abbrev rescale (S : Focus) (a z : ℂ) := S.displ z / (S.scale a : ℂ)

variable (S : Focus)

public lemma tau_ne : S.τ ≠ 0 :=
  sub_ne_zero.mpr fun e ↦ S.lo.ne' (by rw [← Sample.μ,e,norm_one])

public lemma size_nn (z : ℂ) : 0 ≤ S.size z := add_nonneg (norm_nonneg _) (norm_nonneg _)
public lemma scale_pos (a : ℂ) : 0 < S.scale a :=
  add_pos_of_pos_of_nonneg (norm_pos_iff.mpr S.tau_ne) (S.size_nn a)
public lemma scale_ne_zero (a : ℂ) : (S.scale a : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (S.scale_pos a).ne'
public lemma tau_le (a : ℂ) : ‖S.τ‖ ≤ S.scale a :=
  le_add_of_nonneg_right (S.size_nn a)

public lemma size_le (a : ℂ) : S.size a ≤ S.scale a :=
  le_add_of_nonneg_left (norm_nonneg _)
public lemma norm_u (a : ℂ) : ‖S.displ a‖ ≤ S.size a :=
  le_add_of_nonneg_right (norm_nonneg _)
public lemma norm_phi (a : ℂ) : ‖S.φ a‖ ≤ S.size a :=
  le_add_of_nonneg_left (norm_nonneg _)

public lemma u_diff : Differentiable ℂ S.displ :=
  (S.G_entire S.p).sub differentiable_id
public lemma rescale_diff (a : ℂ) : Differentiable ℂ (S.rescale a) :=
  S.u_diff.div_const _

public lemma rescale_eq (a z : ℂ) :
    S.Hret z = z + (S.scale a:ℂ) * S.rescale a z := by
  rw [rescale,mul_div_cancel₀ _ (S.scale_ne_zero _),displ,add_sub_cancel]

public lemma rescale_norm (a z : ℂ) : ‖S.rescale a z‖ = ‖S.displ z‖ / S.scale a := by
  rw [rescale,norm_div,Complex.norm_real,Real.norm_of_nonneg (S.scale_pos a).le]

public lemma rescale_zero (a : ℂ) : S.rescale a 0 = 0 := by
  rw [rescale,displ,S.G_last,sub_zero,zero_div]

public lemma rescale_deriv (a : ℂ) : deriv (S.rescale a) 0 = S.τ / (S.scale a:ℂ) := by
  have d := ((S.G_entire S.p 0).hasDerivAt.sub (hasDerivAt_id' (0:ℂ))).div_const (S.scale a:ℂ)
  exact d.deriv.trans (by rw [S.G_deriv,S.d_last])

public lemma normalized_sum (a : ℂ) :
    ‖S.τ / (S.scale a:ℂ)‖ + ‖S.rescale a a‖ + ‖S.φ a / (S.scale a:ℂ)‖ = 1 := by
  rw [S.rescale_norm,norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (S.scale_pos a).le,
    ← add_div,← add_div,add_assoc]
  exact div_self (S.scale_pos a).ne'

end Focus

end
end MandelbrotArea.Periods.Stationary
