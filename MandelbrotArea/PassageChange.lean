module

public import MandelbrotArea.PassageLaurent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A bound for the radial displacement from small coefficient blocks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}

public lemma inverse_error (p : 1/2 ≤ ‖z‖) (v : 1/2 ≤ r) (w : r ≤ 1) :
    ‖z⁻¹-((r:ℂ)*z)⁻¹‖ ≤ 4*(1-r) := by
  have a : 0 < r := by linarith
  have b : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have h : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne'
  rw [norm_sub_rev,show ((r:ℂ)*z)⁻¹-z⁻¹ = (1-(r:ℂ))/((r:ℂ)*z) by field_simp,
    norm_div,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr w),Complex.norm_of_nonneg a.le]
  have m : (1:ℝ)/4 ≤ r*‖z‖ := by nlinarith
  exact (div_le_div_of_nonneg_left (sub_nonneg.mpr w) (by norm_num) m).trans_eq (by ring)

public lemma decrease (k : ℕ) :
    4*(1-cut (2*k)) ≤ 4/((4:ℝ)^k) := by
  rw [cut,sub_sub_cancel,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

public lemma remainder (p : 0 < k)
    (h : ∀ j : ℕ, let v := 2^j*k
                  (v:ℝ)^3 * block v ≤ 1/10^6)
    (a : z ≠ 0) (m : ‖z‖ < 1) :
    let w := (cut (2*k):ℂ)*z
    ‖param z-z⁻¹-(param w-w⁻¹)‖ ≤ 2/(4^k:ℝ) + 2/(1000*k:ℝ) := by
  have g := cut_mem (k:=2*k) (by omega)
  have b₀ : 0 < cut (2*k) := by linarith [g.1]
  apply le_of_tendsto (change_sum a m b₀ g.2.le).tendsto_sum_nat.norm
  filter_upwards [eventually_ge_atTop (start k)] with N v
  apply (norm_sum_le _ _).trans
  rw [← Finset.sum_range_add_sum_Ico _ v]
  apply add_le_add (short_part m.le p)
  apply le_trans _ (all_partial p h N)
  refine Finset.sum_le_sum (fun n _ ↦ ?_)
  rw [change,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (power_cost b₀.le g.2.le m.le n).1

end
end MandelbrotArea.Passage
