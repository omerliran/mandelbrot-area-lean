module

public import MandelbrotArea.LocalCubicLapWindow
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
import Ray.Schwarz.Mobius

/-!
# A critical value chart univalent at every time
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

/-- The same chart joins the marked cycle to the critical value
and keeps every forward iterate injective. -/
public theorem chart (h : Pull c p n U V φ ψ w) (b : w ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g disk ∧ g 0 = quad c p ∧ g w = c ∧
      ∀ i : ℕ, InjOn ((quad c)^[i] ∘ g) disk := by
  let d := fun z ↦ mobius (w^2) (w*z)
  have a := mem_ball_zero_iff.mp h.inside
  have v := mem_ball_zero_iff.mp (disk_square h.inside)
  have m : MapsTo (fun z ↦ w*z) disk disk := by
    intro z t
    apply mem_ball_zero_iff.mpr
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) a.le).trans_lt (mem_ball_zero_iff.mp t)
  have u : MapsTo d disk disk := (mapsTo_mobius v).comp m
  have e : MapsTo d disk (window w) := by
    intro z t
    refine ⟨u t,?_⟩
    rw [show d z = _ from rfl,mobius_mobius v (mem_ball_zero_iff.mp (m t)),norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr b) (mem_ball_zero_iff.mp t)
  have j : InjOn d disk := (bijOn_mobius v).injOn.comp
    (fun _ _ _ _ l ↦ mul_left_cancel₀ b l) m
  have k : AnalyticOnNhd ℂ d disk := fun z t ↦ (Surgery.Flow.mobius_analytic v _ (m t)).comp
    (analyticAt_const.mul analyticAt_id)
  refine ⟨tailChart c n U ψ ∘ d,fun z t ↦ (h.toCharts.tail_analytic _ (u t)).comp (k _ t),?_,?_,
    fun i ↦ (injective h i).comp j e⟩
  · rw [comp_apply,show d 0 = w^2 by simp [d],h.toCharts.tail_value h.inside,h.src]
  rw [comp_apply,show d w = 0 by simp [d,← sq],h.toCharts.tail_zero]

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
