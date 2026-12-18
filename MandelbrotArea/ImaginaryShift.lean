module

public import MandelbrotArea.ZetaAreas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A Gaussian integer translation kernel

Rotate (y+i)²−4t² by −i, so its real part is strictly positive
on the positive y-axis, regardless of t. The imaginary part of its
reciprocal sums to zero at every nonzero integer displacement.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.ShiftZeta
noncomputable section


open PolynomialGrid PositiveZeta

@[expose] public def shift (a y : ℝ) : ℂ := ⟨2*y, 4*a^2+1-y^2⟩

public lemma square (a y : ℝ) :
    ‖shift a y‖^2 = ((y-2*a)^2+1)*((y+2*a)^2+1) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,shift]
  dsimp only
  ring

public lemma lower (a y : ℝ) :
    |y^2-4*a^2| ≤ ‖shift a y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [square,sq_abs]
  nlinarith [sq_nonneg a,sq_nonneg y]

public lemma readout (a y : ℝ) :
    (1/shift a y).im = (y^2-1-4*a^2) / (((y-2*a)^2+1)*((y+2*a)^2+1)) := by
  rw [one_div,Complex.inv_im,Complex.normSq_eq_norm_sq,square]
  simp only [shift]
  ring

@[expose] public def kernel (t : ℤ) (k : ℕ) := 1/shift t (PositiveZeta.point k)

public lemma bound (t : ℤ) (k : ℕ) : ‖kernel t k‖ ≤ ‖OddKernel.kernel t k‖ := by
  rw [kernel,norm_div,norm_one,OddKernel.kernel,norm_div,norm_one,Real.norm_eq_abs]
  exact one_div_le_one_div_of_le (abs_pos.mpr (OddKernel.denominator _ _))
    (lower _ (PositiveZeta.point _))

public theorem summable (t : ℤ) : Summable (kernel t) :=
  (OddKernel.evaluate t).summable.norm.of_norm_bounded (bound t)

private lemma translated (t : ℕ) (v : 0 < t) (k : ℕ) :
    (kernel t k).im = paired odd (-1) t k / (4*(t:ℝ)) := by
  rw [kernel,readout]
  unfold paired odd
  push_cast
  have u : 0 < (t:ℝ) := by exact_mod_cast v
  field_simp
  ring

public theorem sum (t : ℤ) :
    HasSum (fun k ↦ (kernel t k).im) (if t=0 then PositiveZeta.factor else 0) := by
  split_ifs with e
  · subst t
    refine constant_sum.congr_fun fun k ↦ ?_
    simp only [kernel,readout,Int.cast_zero,PositiveZeta.point]
    ring
  have u := (Complex.hasSum_im (summable t).hasSum).summable
  rw [u.hasSum_iff_tendsto_nat]
  have v (k : ℕ) : (kernel t k).im = paired odd (-1) t.natAbs k / (4*t.natAbs) := by
    rw [← translated _ (Int.natAbs_pos.mpr e),kernel,kernel,shift,shift]
    simp [sq_abs]
  simp_rw [v,← Finset.sum_div]
  simpa using (pair_odd t.natAbs).div_const (4*t.natAbs:ℝ)

end
end MandelbrotArea.ShiftZeta
