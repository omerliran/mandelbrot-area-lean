module

public import MandelbrotArea.CubicGuardMark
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A guarded return from comparison only at closer visits
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shield

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


public theorem chart_data (k : 1 ≤ K) :
    ∃ κ β L : ℝ, 0 < κ ∧ 0 < β ∧ 2048 ≤ L ∧
    ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → ‖dyn c (n+1)‖ ≤ K →
      (∀ j < n, ‖critical j c‖ ≤ ‖critical n c‖ →
        ‖dyn c (n+1)‖ ≤ K * ‖dyn c (j+1)‖) →
      ∃ i ≤ n, ‖critical i c‖ < 2048*‖critical n c‖ ∧
        ‖critical n c‖ ≤ L*‖critical i c‖ ∧
        ‖dyn c (i+1)‖ ≤ L ∧ Guarded c i κ β := by
  let τ := 1/(8*K)
  have k₀ := zero_lt_one.trans_le k
  have q : 0 < τ := by unfold τ; positivity
  have b : τ ≤ 1/8 := by
    unfold τ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [k]
  obtain ⟨α,C,d⟩ := saving
  obtain ⟨σ,u⟩ := short_exists q
  have H := d.jointBound_pos q u
  refine ⟨_,_,2048*(1+jointBound α C τ σ),d.coefficient_pos q u,d.rate_pos,
    by linarith only [H],?_⟩
  intro c n s t y
  let R := 2*‖critical n c‖
  have P := norm_pos_iff.mpr (s.no_center n)
  have p : 0 < R := by unfold R; positivity
  have Y : ∀ j ≤ n, dist (critical j c) c < τ*R^2 →
      2*τ*‖dyn c (n+1)‖ < ‖dyn c j‖ := by
    rintro (_|j) l a
    · rw [show ‖dyn c 0‖ = 1 by simp [dyn,orbit]]
      unfold τ
      field_simp
      linarith only [t,k₀]
    rw [Gap.square_distance] at a
    have v : ‖critical j c‖ ≤ ‖critical n c‖ := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) P.le
      have B := mul_le_mul_of_nonneg_right b (sq_nonneg R)
      unfold R at B a
      linarith only [a,B,sq_nonneg ‖critical n c‖]
    have m := y j (by omega) v
    have r := norm_pos_iff.mpr (no_short s (j+1)).nonzero
    unfold τ
    field_simp
    linarith only [m,mul_pos k₀ r]
  obtain ⟨i,l,f,g,v,w,h,_⟩ := observed s d p q b u (n:=n) rfl Y
  have V := h.toControlled.toVisit.near
  have a := h.toControlled.comparable s d p q u
  have e := h.toControlled.before d p q u
  refine ⟨i,l,?_,?_,?_,h.guarded s d p q u⟩
  · unfold R at V
    linarith only [V]
  · unfold R at a
    linarith only [a,norm_nonneg (critical i c),mul_pos H (norm_pos_iff.mpr (s.no_center i))]
  rw [Rescaling.critical_step]
  linarith only [e,mul_le_mul_of_nonneg_right V.le (norm_nonneg (dyn c i))]
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
