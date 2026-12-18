module

public import MandelbrotArea.DistortionLoss
public import MandelbrotArea.DistortionSlit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The terminal disk and the radial positions of every excised critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Surgery Renorm
open Renorm.Contraction

variable {R τ C : ℝ} {Q : Cuts} {G : ℂ → ℂ} {V : ↑components}


variable {p : Run c R τ L}

public lemma excluded (p : Run c R τ L) (m : j ∈ p.cuts.indices) :
    critical j c ∉ p.target '' Renorm.disk := by
  have t := p.history.entries j m
  have b := t.visit
  intro a
  obtain ⟨z,f,e⟩ := p.history.inside j m a
  have h := b.chart.critical_value b.inside b.here
  have y := b.chart.target.inj (t.trim.into f) b.inside (e.trans h)
  have g := t.trim.avoids z f
  rw [y,dist_self] at g
  have w := mem_ball_zero_iff.mp b.inside
  linarith only [g,w]

/-- The square of the radial deficit, for *any* point of the ambient disk
omitted by the terminal target, including all the earlier removed disks. -/
public theorem radial_deficit (u : Carve.Budget C) (l : 0 < L) (p : Run c R τ L)
    (y : ‖z‖ < 1024*R) (e : z ∉ p.target '' Renorm.disk) :
    (L * (1024*R - ‖z‖))^2 ≤ 2^65*C*R^2 := by
  have r := p.first.pos
  have t := p.visit.chart
  have a := omitted_loss (by positivity) t.target t.base t.bound y e
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg L),
    mul_le_mul_of_nonneg_right (decay_radius u l p) r.le]

/-- The disk lost in the worst direction has relative thickness O(1/L). -/
public theorem interior_disk (u : Carve.Budget C) (l : 0 < L) (p : Run c R τ L) :
    ball (0:ℂ) ((1024 - √(2^65*C) / L)*R) ⊆ p.target '' Renorm.disk := by
  intro z m
  by_contra h
  have r := p.first.pos
  have a := mem_ball_zero_iff.mp m
  have q : ‖z‖ < 1024*R := a.trans_le
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) r.le)
  have d : √(2^65*C) * R < L*(1024*R - ‖z‖) := by
    field_simp at a
    linarith only [a]
  have h' := pow_lt_pow_left₀ d (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,Real.sq_sqrt (by have := u.1; positivity)] at h'
  exact (radial_deficit u l p q h).not_gt h'

/-- All the nonterminal visits lie in the same thin outer annulus. -/
public theorem critical_rim (u : Carve.Budget C) (l : 0 < L) (p : Run c R τ L)
    (m : j ∈ p.cuts.indices) :
    (1024 - √(2^65*C) / L)*R ≤ ‖critical j c‖ ∧ ‖critical j c‖ < 1024*R :=
  ⟨le_of_not_gt fun h ↦ excluded p m (interior_disk u l p (mem_ball_zero_iff.mpr h)),
    (p.history.entries j m).visit.near⟩

end
end MandelbrotArea.Periods.Distortion
