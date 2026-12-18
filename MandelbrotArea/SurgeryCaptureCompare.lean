module

public import MandelbrotArea.SurgeryCaptureSlopes
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# The complex spatial derivative on compact subdisks of a stable chart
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

public theorem compare (k : ℕ) (l : ‖z‖ ≤ 1/128) :
    ‖mulAt c (g z) ((n+1)*k) - mulAt c p (n+1)^k‖ ≤ 392*‖z‖ := by
  obtain ⟨f,a,m,h,v,e⟩ := d.normalize k
  have j : ‖z‖ < 1/2 := by linarith only [l]
  have u : ‖z‖ < 1 := by linarith only [l]
  have t := Complex.norm_le_norm_of_mapsTo_ball a.differentiableOn
    (m.mono_right ball_subset_closedBall) h u
  have q := analytic_variation j a m
  have r : ‖deriv f z‖ ≤ 2 := by
    have p := pow_le_one₀ (norm_nonneg _) d.phase.multiplier_lt.le (n:=k)
    have b := norm_sub_norm_le (deriv f z) (deriv f 0)
    rw [v,norm_pow] at b
    rw [v] at q
    linarith only [p,q,b,l]
  have w := univalent_variation j d.chart.analytic d.chart.bij.injOn
  have y := univalent_variation (t.trans_lt j) d.chart.analytic d.chart.bij.injOn
  have s : ‖deriv g 0‖ ≤ 2*‖deriv g z‖ := by
    have b := norm_sub_norm_le (deriv g 0) (deriv g z)
    rw [norm_sub_rev] at b
    linarith only [w,b,mul_le_mul_of_nonneg_left l d.pos.le,d.pos]
  have o : 0 < ‖deriv g z‖ := by linarith only [s,d.pos]
  have x := mem_ball_zero_iff.mpr u
  have i : g ∘ f =ᶠ[𝓝 z] (quad c)^[(n+1)*k] ∘ g := by
    filter_upwards [isOpen_ball.eventually_mem x] with z hz using e z hz
  have ip := i.deriv_eq
  rw [deriv_comp _ (d.chart.analytic _ (m x)).differentiableAt (a _ x).differentiableAt,
    deriv_comp _ (state _ _ _).2.differentiableAt (d.chart.analytic _ x).differentiableAt,
    (state c (g z) _).2.deriv] at ip
  have eq : (mulAt c (g z) ((n+1)*k) - deriv f 0) * deriv g z =
      (deriv g (f z)-deriv g z)*deriv f z + (deriv f z-deriv f 0)*deriv g z := by
    rw [sub_mul,mulAt,← ip]
    ring
  have b : ‖deriv g (f z)-deriv g z‖ ≤ 192*‖deriv g z‖*‖z‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (deriv g 0) _).trans
    rw [norm_sub_rev (deriv g 0)]
    linarith only [w,y,mul_le_mul_of_nonneg_left t d.pos.le,
      mul_le_mul_of_nonneg_right s (norm_nonneg z)]
  apply le_of_mul_le_mul_right _ o
  rw [← v,← norm_mul,eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  linarith only [mul_le_mul_of_nonneg_right q o.le,mul_le_mul b r (norm_nonneg _)
    (by positivity)]

end Large

end Capture

end
end MandelbrotArea.Periods.Surgery
