module

public import MandelbrotArea.StringIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A spherical and a logarithmic estimate for the inverse derivatives
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

open Recurrence

namespace StringOfDisks
variable (h : StringOfDisks c n G)
include h

public theorem radial (q : clearance c n (scale G n)) (l : ∀ i ∈ I, i < n) :
    RadialBound I (fun i ↦ ‖G i 0‖^2) (fun i ↦ scale G i^2/27744) := by
  refine ⟨fun _ _ ↦ by positivity,?_⟩
  intro j m J t b
  have p := norm_pos_iff.mpr ((h.separated l).at_ne m Charts.center_mem)
  rw [← Finset.sum_div,div_le_iff₀ (by norm_num),mul_comm]
  exact h.area q (fun _ v ↦ l _ (t v)) p (fun i v ↦ le_of_sq_le_sq (b i v) p.le)

public theorem spherical (q : clearance c n (scale G n)) (l : ∀ i ∈ I, i < n) (p : 0 < A) :
    ∑ i ∈ I, (scale G i * A / (A^2+‖G i 0‖^2))^2 ≤ 27744 := by
  have v := (h.radial q l).sphere (sq_pos_of_pos p)
  apply (div_le_one (by norm_num : (0:ℝ) < 27744)).mp
  rw [Finset.sum_div]
  refine le_trans (Finset.sum_le_sum ?_) v
  intro i _
  rw [div_pow,mul_pow]
  exact le_of_eq (by ring)

public theorem logarithmic (q : clearance c n (scale G n)) (l : ∀ i ∈ I, i < n)
    (p : 0 < A) (v : 0 < B) (b : ∀ i ∈ I, ‖G i 0‖ ≤ A) :
    ∑ i ∈ I, scale G i ^ 2 / (B^2 + ‖G i 0‖^2) ≤
      27744 * (Real.log (B^2+A^2) - Real.log (B^2)) := by
  have k := (h.radial q l).log_bound (sq_pos_of_pos v)
  have g : (∑ i ∈ I, scale G i^2/27744) ≤ A^2 := by
    rw [← Finset.sum_div,div_le_iff₀ (by norm_num),mul_comm]
    exact h.area q l p b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (k.trans (sub_le_sub (Real.log_le_log (by positivity) (add_le_add le_rfl g)) le_rfl))
    (by norm_num : (0:ℝ) ≤ 27744))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ ↦ le_of_eq (by ring))

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
