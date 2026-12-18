module

public import MandelbrotArea.SurgeryHorizonAvoid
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
# Relative distances to precritical points throughout one basin
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


namespace Model

variable (d : Model c p n U W φ ψ f w)
include d

public lemma separation (e : (quad c)^[j] y = 0) :
    (1-‖mulAt c p (n+1)‖) * ‖deriv (tailChart c n U ψ) 0‖ ≤
      2048 * dist y c := by
  let r := (1-‖mulAt c p (n+1)‖)/512
  have l : ball (0:ℂ) r ⊆ Renorm.disk :=
    ball_subset_ball (by unfold r; linarith only [d.lower])
  by_contra! u
  have t : y ∈ ball (tailChart c n U ψ 0) (r * ‖deriv (tailChart c n U ψ) 0‖ / 4) := by
    rw [d.toCharts.tail_zero,mem_ball]
    unfold r
    linarith only [u]
  obtain ⟨z,b,rfl⟩ := koebe_quarter' (d.toCharts.tail_analytic.mono l)
    (d.toCharts.tail_inj.mono l) t
  exact d.avoids (mem_ball_zero_iff.mp b) j e

public lemma spread (b : z ∈ Renorm.disk)
    (v : (1-‖mulAt c p (n+1)‖)^3/4096 ≤ 1-‖z‖) :
    (1-‖mulAt c p (n+1)‖)^6 * dist (tailChart c n U ψ z) c ≤
      4096^2 * ‖deriv (tailChart c n U ψ) 0‖ := by
  have l := mem_ball_zero_iff.mp b
  have m := chart_slope d.toCharts.tail_analytic d.toCharts.tail_inj le_rfl l
  rw [d.toCharts.tail_zero] at m
  have t := sub_pos.mpr d.unit
  have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v 2)
    (dist_nonneg (x:=tailChart c n U ψ z) (y:=c))
  linarith only [j,m]

public lemma compare (b : z ∈ Renorm.disk)
    (v : (1-‖mulAt c p (n+1)‖)^3/4096 ≤ 1-‖z‖)
    (e : (quad c)^[j] y = 0) :
    dist (tailChart c n U ψ z) c ≤ (32/(1-‖mulAt c p (n+1)‖))^7 * dist y c := by
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (sub_pos.mpr d.unit) _)]
  linarith only [d.separation e,mul_le_mul_of_nonneg_left (d.spread b v)
    (sub_nonneg.mpr d.unit.le)]

end Model

end Horizon

end
end MandelbrotArea.Periods.Surgery
