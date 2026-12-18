module

public import MandelbrotArea.SurgeryCaptureTail
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The chart radius compared to the marked critical point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Capture

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


namespace Large

variable (d : Large c p n g U)
include d

public theorem center (h : 1/32 ≤ ‖mulAt c p (n+1)‖) :
    ‖deriv g 0‖ ≤ 1024*‖p‖ := by
  by_contra! e
  have t : (0:ℂ) ∈ ball (g 0) (‖deriv g 0‖/4) := by
    rw [mem_ball,d.at_zero,dist_zero_left]
    linarith only [e,norm_nonneg p]
  obtain ⟨z,v,l⟩ := koebe_quarter d.chart.analytic d.chart.bij.injOn t
  have m := mem_ball_zero_iff.mp v
  have k := Univalent.lower_growth d.chart.analytic d.chart.bij.injOn m
  rw [l,d.at_zero,zero_sub,norm_neg,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at k
  have y : ‖z‖ < 1/256 := by
    apply lt_of_mul_lt_mul_right _ d.pos.le
    linarith only [k,e,mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (show 1+‖z‖ ≤ 2 by linarith only [m]) 2) (norm_nonneg p)]
  obtain ⟨f,a,o,j,q,r⟩ := d.normalize 1
  have u : g ∘ f =ᶠ[𝓝 z] (quad c)^[n+1] ∘ g := by
    filter_upwards [isOpen_ball.eventually_mem v] with x b using by simpa using r x b
  have b := u.deriv_eq
  rw [deriv_comp _ (d.chart.analytic _ (o v)).differentiableAt (a _ v).differentiableAt,
    deriv_comp _ (state _ _ _).2.differentiableAt (d.chart.analytic _ v).differentiableAt,
    l,(return_derivatives c n).1,zero_mul] at b
  have w := (mul_eq_zero.mp b).resolve_left
    (d.chart.bij.injOn.deriv_ne_zero isOpen_ball (o v) (d.chart.analytic _ (o v)))
  have r := analytic_variation (show ‖z‖ < 1/2 by linarith only [y]) a o
  rw [w,q,pow_one,zero_sub,norm_neg] at r
  linarith only [h,y,r]

end Large

end Capture

end
end MandelbrotArea.Periods.Surgery
