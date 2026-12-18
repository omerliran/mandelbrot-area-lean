module

public import MandelbrotArea.PushInverseMean
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Exterior reciprocal moments obtained on a smaller annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm
namespace Nearby

public lemma localize_dist (v : 0 < r) (y z : ℂ) :
    dist (localize y r z) y = r * ‖z‖ := by
  rw [dist_eq_norm,localize,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg v.le]

public lemma term_continuous (p : 0 < r) (q : 4*r < dist x y)
    (a : ℂ) (k : ℕ) :
    ContinuousOn (transform y r k (fun z ↦ a/(z-x))) closedBand := by
  have b : Continuous (localize y r) := by unfold localize;fun_prop
  apply ContinuousOn.div
  · exact continuousOn_const.div (b.continuousOn.sub continuousOn_const) (fun z m ↦ by
      intro e
      have t : localize y r z = x := sub_eq_zero.mp e
      rw [← t,localize_dist p] at q
      linarith only [q,mul_le_mul_of_nonneg_left (show ‖z‖ ≤ 4 from m.2) p.le])
  · exact continuousOn_id.pow _
  · exact fun z t ↦ pow_ne_zero _ (norm_pos_iff.mp
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) t.1))

public lemma band_average (p : 0 < r) (q : ∀ i < n, 4*r < dist (X i) y) (D : ℕ → ℂ) (k : ℕ) :
    (∫ z in band, transform y r k (poles n X D) z) =
      (7*π) • (-((r:ℂ)^k) * sample (test y k) n X D) := by
  let f := fun i ↦ transform y r k (fun z ↦ D i/(z-X i))
  have t (i) (m : i ∈ Finset.range n) : ContinuousOn (f i) closedBand :=
    term_continuous p (q i (Finset.mem_range.mp m)) _ k
  have a : transform y r k (poles n X D) = fun z ↦ ∑ i ∈ Finset.range n, f i z := by
    funext z; simp only [f,transform,poles,Finset.sum_div]
  rw [a]
  apply band_constant (continuousOn_finsetSum _ t)
  intro R h
  have v : 0 < R := lt_trans (by norm_num) h.1
  have u (i) (m : i ∈ Finset.range n) : CircleIntegrable (f i) 0 R := by
    apply ContinuousOn.circleIntegrable v.le
    apply (t i m).mono
    intro z b
    rw [mem_sphere,dist_zero_right] at b
    change ‖z‖ ∈ Icc (3:ℝ) 4
    rw [b];exact Ioo_subset_Icc_self h
  rw [Real.circleAverage_fun_sum u,sample,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i m ↦ average_one v p
    (by linarith only [mul_lt_mul_of_pos_left h.2 p,q i (Finset.mem_range.mp m)]) (D i) k

end Nearby

end
end MandelbrotArea.Periods.Pushforward
