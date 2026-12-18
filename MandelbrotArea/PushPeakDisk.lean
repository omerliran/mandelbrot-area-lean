module

public import MandelbrotArea.PushPeak
public import MandelbrotArea.CriticalJump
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
# A disk for the parameter calculation from an isolated return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

public theorem gap_charts (p : 0 < R) (q : ∀ i < n, R ≤ dist (critical i c) (critical n c)) :
    ∃ U V φ ψ, Charts c n U V φ ψ ∧ ‖deriv ψ 0‖ = R := by
  obtain ⟨g,b⟩ := Clear.lift p fun i m ↦ by rw [← dist_eq_norm];exact q i m
  have a : AnalyticOnNhd ℂ (fun z ↦ g z - c) disk :=
    fun z d ↦ (b.ana z d).sub analyticAt_const
  obtain ⟨φ,d,l,k⟩ := square_chart a (fun _ s _ t x ↦ b.injective s t (sub_left_injective x))
    (sub_eq_zero.mpr b.mark)
  have t : AnalyticOnNhd ℂ (Clear.target c n R) disk :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have j : InjOn (Clear.target c n R) disk := fun _ _ _ _ e ↦ mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr p.ne') (add_left_cancel e)
  refine ⟨_,_,φ,Clear.target c n R,⟨d,DiskMap.of_bij t j.bijOn_image,l,?_⟩,?_⟩
  · intro z hz
    rw [iterate_succ_apply,quad,k _ hz,sub_add_cancel,b.solves _ (disk_square hz)]
  · have e : HasDerivAt (Clear.target c n R) R 0 := by
      unfold Clear.target
      simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).const_add (critical n c)
    rw [e.deriv,Complex.norm_real,Real.norm_of_nonneg p.le]

public lemma gap_floor (s : InfiniteReturns c)
    (q : ∀ i < n, ‖critical n c‖ ≤ dist (critical i c) (critical n c)) :
    ‖invDyn c n‖ ≤ 16 * ‖critical n c‖ := by
  have u := norm_pos_iff.mpr (s.no_center n)
  have b := separated s u q
  rw [invDyn,norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (s.nonzero n))]
  apply le_of_mul_le_mul_left _ u
  linarith only [b]

public lemma gap_clear (e : clearance c n B) (h : 2 * ‖critical n c‖ ≤ B) (i : ℕ) (w : i < n) :
    B/2 ≤ dist (critical i c) (critical n c) := by
  rw [dist_eq_norm]
  linarith only [h,e i w,norm_sub_norm_le (critical i c) (critical n c)]

end
end MandelbrotArea.Periods.Pushforward
