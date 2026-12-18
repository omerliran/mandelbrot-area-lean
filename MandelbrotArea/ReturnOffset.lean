module

public import MandelbrotArea.BasinEnergy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sharp control of the internal critical value

In source coordinates the inclusion is a disk self-map f with
f(w²)=w. If 2|w| ≤ s(1+|w|²), Schwarz-Pick gives |f(0)| ≤ s/(2−s).
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

open scoped ComplexConjugate

public lemma sharp_offset (a : AnalyticOnNhd ℂ f disk) (m : MapsTo f disk disk)
    (b : w ∈ disk) (e : f (w^2) = w) {s : ℝ} (l : 2*‖w‖ ≤ s*(1+‖w‖^2)) :
    (2-s)*‖f 0‖ ≤ s := by
  have d := (a.contDiffOn isOpen_ball.uniqueDiffOn).dist_le_mul_mobius_of_mapsTo_unit_ball
    (m.mono_right ball_subset_closedBall) (mem_ball_zero_iff.mp (disk_square b))
    (show ‖(0:ℂ)‖ < 1 by simp)
  rw [mobius_zero,e,norm_pow] at d
  have u := mem_ball_zero_iff.mp (m Charts.center_mem)
  have v : ‖1 - conj w * f 0‖ ≤ 1-‖f 0‖^2 + ‖w-f 0‖*‖f 0‖ := by
    have t := norm_add_le (1-conj (f 0)*f 0) (conj (f 0-w)*f 0)
    rw [map_sub,show 1-conj (f 0)*f 0 + (conj (f 0)-conj w)*f 0 = 1-conj w*f 0 by ring,
      ← map_sub,norm_mul,RCLike.norm_conj,norm_sub_rev (f 0),Complex.conj_mul',
      ← Complex.ofReal_one,← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg (f 0)])] at t
    exact t
  have j := mem_ball_zero_iff.mp b
  have k : ‖f 0‖*‖w‖^2 ≤ 1 := (mul_le_of_le_one_left (by positivity) u.le).trans
    (pow_le_one₀ (norm_nonneg _) j.le)
  have y : ‖f 0‖*(1-‖w‖+‖w‖^2) ≤ ‖w‖ := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+‖w‖ by positivity)
    have g := norm_sub_norm_le (f 0) w
    rw [norm_sub_rev] at g
    linarith [mul_le_mul_of_nonneg_right v (sq_nonneg ‖w‖),
      mul_le_mul_of_nonneg_right g (sub_nonneg.mpr k)]
  apply le_of_mul_le_mul_right _ (show 0 < 1+‖w‖^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right l (norm_nonneg (f 0))]

namespace Pull
variable {φ ψ : ℂ → ℂ} (h : Pull c p n U V φ ψ w)
include h

public lemma transition :
    ∃ f, AnalyticOnNhd ℂ f disk ∧ MapsTo f disk disk ∧ f (w^2) = w ∧
      ∀ z ∈ disk, φ (f z) = ψ z := by
  obtain ⟨f,a,m,l⟩ := factor_chart h.source h.target.analytic
    (h.target.bij.mapsTo.mono_right h.nested)
  exact ⟨f,a,m,h.source.bij.injOn (m (disk_square h.inside)) h.inside
    ((l _ (disk_square h.inside)).trans (h.dst.trans h.src.symm)),l⟩

public lemma chain (a : AnalyticOnNhd ℂ f disk) (m : MapsTo f disk disk)
    (v : ∀ z ∈ disk, φ (f z) = ψ z) :
    J n c * deriv (tailChart c n U ψ) 0 =
      deriv (tailChart c n U ψ) (f 0 ^ 2) * (2*f 0*deriv f 0) := by
  have e : tailChart c n U ψ ∘ (fun z ↦ f z ^ 2) =ᶠ[𝓝 0] quad c ∘ ψ := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    exact (h.toCharts.tail_value (m hz)).trans (congrArg (quad c) (v z hz))
  have d := (h.toCharts.tail_analytic _ (disk_square (m Charts.center_mem))).differentiableAt
  have t := d.hasDerivAt.comp 0
    ((a _ Charts.center_mem).differentiableAt.hasDerivAt.fun_pow 2)
  have l := (quad_deriv c (ψ 0)).comp 0 (h.target.analytic _ Charts.center_mem).differentiableAt.hasDerivAt
  have y := l.unique (t.congr_of_eventuallyEq e.symm)
  norm_num [h.toCharts.value] at y
  rw [J,H,mul_assoc,mul_assoc,h.toCharts.tail_deriv,← mul_assoc,y]

end Pull

end
end MandelbrotArea.Periods.ReturnJet
