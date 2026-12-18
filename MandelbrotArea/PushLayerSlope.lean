module

public import MandelbrotArea.PushLayerSum
import Mathlib.Analysis.Complex.Schwarz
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
# Derivative growth forces a quantitative loss of area
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Layer

public lemma BoundedAt.slope (h : BoundedAt c c n t) (s : c ∈ M) (p : 0 ≤ t) :
    ‖dyn c n‖*t ≤ 7 := by
  rcases p.eq_or_lt with e|q
  · simp [← e]
  have i : Differentiable ℂ ((quad c)^[n]) :=
    fun z ↦ (state c z n).2.differentiableAt
  have j : MapsTo ((quad c)^[n]) (ball c t) (closedBall ((quad c)^[n] c) 7) := by
    intro z w
    rw [mem_closedBall,dist_eq_norm,← critical_eq]
    exact (norm_sub_le _ _).trans (add_le_add (h z w) (critical_bound s n) |>.trans (by norm_num))
  have e := Complex.norm_deriv_le_div_of_mapsTo_ball i.differentiableOn j q
  rw [(state c c n).2.deriv,le_div_iff₀ q] at e
  exact e

public theorem lower (s : c ∈ M) (p : 0 ≤ R) (a : R ≤ 1)
    (b : 14 ≤ ‖dyn c n‖ * R) :
    π * R^2 ≤ 1024^2 * n * exitArea c n R := by
  have j : ‖c‖ ≤ 2 := critical_bound s 0
  obtain ⟨t,q,_,h,e⟩ := ledger (by linarith : ‖c‖ ≤ 3) j (le_refl n) p a
  have d : 0 < ‖dyn c n‖ := pos_of_mul_pos_left (by linarith : 0 < ‖dyn c n‖*R) p
  have l : 2*t ≤ R := le_of_mul_le_mul_left (by linarith only [b,h.slope s q]) d
  have m := e.trans (mul_le_mul_of_nonneg_left (spent_le c c n R t) (by positivity))
  have k : R^2 ≤ 4 * (R-t)^2 := by nlinarith
  unfold exitArea
  have z := Real.pi_pos
  field_simp at m
  linarith only [m,mul_le_mul_of_nonneg_left k z.le]

end Layer

end
end MandelbrotArea.Periods.Pushforward
