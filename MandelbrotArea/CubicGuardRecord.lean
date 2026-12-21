module

public import MandelbrotArea.CubicGuardChart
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
# Comparable protected scales at derivative records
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


/-- Each low time has such a return. Only the derivative at the
selected return enters the possible loss in the disk radius. -/
public theorem low (k : 1 ≤ K) :
    ∃ κ β L : ℝ, 0 < κ ∧ 0 < β ∧ 2048 ≤ L ∧
    ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Low c K (n+1) →
      ∃ i ≤ n, ‖critical i c‖ < 2048*‖critical n c‖ ∧
        ‖critical n c‖ ≤ L*‖critical i c‖ ∧
        ‖dyn c (n+1)‖ ≤ K*‖dyn c (i+1)‖ ∧
        ‖dyn c (i+1)‖ ≤ L ∧ Guarded c i κ β := by
  obtain ⟨κ,β,L,p,q,u,F⟩ := chart_data k
  refine ⟨κ,β,L,p,q,u,?_⟩
  intro c n s h
  obtain ⟨i,a,b,d,t,r⟩ := F s h.bounded (fun j e _ ↦ h (j+1) (by omega))
  exact ⟨i,a,b,d,h (i+1) (by omega),t,r⟩

public lemma protection (p : 0 < κ) (q : 0 < β) (a : 0 < δ)
    (e : δ ≤ ‖dyn c (i+1)‖) (h : Guarded c i κ β) :
    Gap.Shielded c i (max 1 (κ * δ^β)⁻¹) := by
  intro j l x y
  have u : Carve.mass c i κ β * ‖critical i c‖^2 ≤ dist x c :=
    le_of_not_gt fun b ↦ h.disk.avoids j l x (mem_ball.mpr b) y
  have v : κ*δ^β ≤ Carve.mass c i κ β :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow a.le e q.le) p.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)
  rw [le_inv_mul_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right v (sq_nonneg _)).trans u

/-- A lower bound on exit derivatives in a fixed disk gives a
shielded return, with no condition elsewhere on the orbit. -/
public theorem bounded (k : 1 ≤ K) (a : 0 < δ) :
    ∃ B L : ℝ, 1 ≤ B ∧ 2048 ≤ L ∧
    ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → ‖dyn c (n+1)‖ ≤ K →
      (∀ j ≤ n, ‖critical j c‖ ≤ 2048*‖critical n c‖ → δ ≤ ‖dyn c (j+1)‖) →
      ∃ i ≤ n, ‖critical i c‖ < 2048*‖critical n c‖ ∧
        ‖critical n c‖ ≤ L*‖critical i c‖ ∧
        δ ≤ ‖dyn c (i+1)‖ ∧ ‖dyn c (i+1)‖ ≤ L ∧ Gap.Shielded c i B := by
  have K₀ := zero_lt_one.trans_le k
  obtain ⟨κ,β,L,p,q,u,F⟩ := chart_data (show 1 ≤ max K (K/δ) from k.trans (le_max_left ..))
  refine ⟨max 1 (κ * δ^β)⁻¹,L,le_max_left ..,u,?_⟩
  intro c n s t y
  have M (j : ℕ) (v : j < n) (e : ‖critical j c‖ ≤ ‖critical n c‖) :
      ‖dyn c (n+1)‖ ≤ max K (K/δ) * ‖dyn c (j+1)‖ := by
    have Y := y j v.le (by linarith only [e,norm_nonneg (critical n c)])
    have W := mul_le_mul (le_max_right K (K/δ)) Y a.le (K₀.le.trans (le_max_left ..))
    exact t.trans ((div_mul_cancel₀ K a.ne').symm.le.trans W)
  obtain ⟨i,l,b,d,w,h⟩ := F s (t.trans (le_max_left ..)) M
  have z := y i l b.le
  exact ⟨i,l,b,d,z,w,protection p q a z h⟩
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
