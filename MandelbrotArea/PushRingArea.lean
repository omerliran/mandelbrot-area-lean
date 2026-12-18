module

public import MandelbrotArea.PushLayerSlope
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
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
# Locating escaped area in every annulus beyond a derivative scale
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

public lemma point (p : 0 < R) (b : 6 ≤ ‖dyn c m‖ * R) :
    ∃ z ∈ sphere c R, 5 < ‖(quad c)^[m] z‖ := by
  by_contra! h
  have i : Differentiable ℂ ((quad c)^[m]) :=
    fun z ↦ (state c z m).2.differentiableAt
  have e := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p i.diffContOnCl h
  rw [(state c c m).2.deriv,le_div_iff₀ p] at e
  unfold dyn at b
  linarith only [b,e]

public theorem local_area (h : ‖c‖ ≤ 2) (y : ‖x‖ ≤ 3) (d : 5 < ‖(quad c)^[m] x‖)
    (p : 0 ≤ r) (a : r ≤ 1) :
    π*r^2 ≤ 512^2*m*volume.real (ball x r ∩ gone c m) := by
  obtain ⟨t,q,_,b,e⟩ := Layer.ledger y h (le_refl m) p a
  have v : t = 0 := q.eq_or_lt.elim Eq.symm fun l ↦
    False.elim (d.not_ge (b x (mem_ball_self l)))
  have u := e.trans (mul_le_mul_of_nonneg_left (Layer.spent_le c x m r t) (by positivity))
  rw [v,sub_zero] at u
  have z := Real.pi_pos
  field_simp at u
  linarith only [u]

public theorem annular_area (h : ‖c‖ ≤ 2) (p : 0 < r)
    (d : 6 ≤ ‖dyn c m‖ * R) (v : r ≤ R) (t : R ≤ 1) :
    ∃ x, dist x c = R ∧ π*r^2 ≤ 512^2*m*volume.real (ball x r ∩ gone c m) := by
  obtain ⟨x,u,b⟩ := point (p.trans_le v) d
  rw [mem_sphere] at u
  have l : ‖x‖ ≤ 3 := by
    rw [← dist_zero_right]
    linarith only [h,t,dist_triangle x c 0,u,dist_zero_right c]
  exact ⟨x,u,local_area h l b p.le (v.trans t)⟩

end Rings

end
end MandelbrotArea.Periods.Pushforward
