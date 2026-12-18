module

public import MandelbrotArea.PeakBound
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination


/-!
# A uniform Wronskian bound for three nonvanishing analytic functions

This is the zero-free case of the affine relation F + G = 1 + H,
with all three functions normalized at the origin.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Cartan
noncomputable section


variable {z w : ℂ} {r R d t B x M P : ℝ} {f g h F G H : ℂ → ℂ}

public lemma peak_cap (p : 1 ≤ x) (v : x ≤ 1+4*Real.log (limitCost x)) : x ≤ 1200 := by
  have y := one_pos.trans_le p
  have u := Real.log_le_sub_one_of_pos (show 0 < x/2^7 by positivity)
  rw [Real.log_div y.ne' (by norm_num),Real.log_pow] at u
  rw [limitCost,Real.log_mul (by norm_num) (pow_ne_zero _ (one_pos.trans_le
    (jetCost_one p)).ne'),Real.log_pow,jetCost,Real.log_mul (by norm_num)
    (pow_ne_zero _ y.ne'),Real.log_pow,show (65536:ℝ) = 2^16 by norm_num,Real.log_pow] at v
  push_cast at u v
  linarith only [v,u,Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num),
    Real.log_le_sub_one_of_pos (show 0 < (12:ℝ) by norm_num)]

public lemma cost_mono (u : 1 ≤ x) (v : x ≤ t) : limitCost x ≤ limitCost t := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (zero_le_one.trans (jetCost_one u))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans u) v _) (by norm_num)

public theorem Triple.landau (a : Triple F G H f g h) :
    ‖wr F G 0‖ ≤ limitCost 1200 := by
  rcases le_total ‖wr F G 0‖ 1 with k|k
  · exact k.trans (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (jetCost_one (by norm_num))))
  obtain ⟨z,d,x,p⟩ := a.peak
  have b := (a.interior p (mem_closedBall_self (by linarith only [p.rad]))).1
  rw [a.at_zero] at b
  exact b.trans (cost_mono p.one (peak_cap p.one (a.estimate p k)))

public structure Relation (F G H : ℂ → ℂ) (a : ℂ) (R : ℝ) : Prop where
  left : AnalyticOnNhd ℂ F (ball a R)
  right : AnalyticOnNhd ℂ G (ball a R)
  top : AnalyticOnNhd ℂ H (ball a R)
  zero : F a = 1 ∧ G a = 1 ∧ H a = 1
  nz : ∀ z ∈ ball a R, F z ≠ 0 ∧ G z ≠ 0 ∧ H z ≠ 0
  rel : ∀ z ∈ ball a R, F z + G z = 1 + H z

public theorem landau (d : Relation F G H 0 2) : ‖wr F G 0‖ ≤ limitCost 1200 := by
  obtain ⟨f,b⟩ := logPair d.left (fun _ v ↦ (d.nz _ v).1) d.zero.1
  obtain ⟨g,c⟩ := logPair d.right (fun _ v ↦ (d.nz _ v).2.1) d.zero.2.1
  obtain ⟨h,e⟩ := logPair d.top (fun _ v ↦ (d.nz _ v).2.2) d.zero.2.2
  exact (show Triple F G H f g h from ⟨b,c,e,d.rel⟩).landau

end
end MandelbrotArea.Cartan
