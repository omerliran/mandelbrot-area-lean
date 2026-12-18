module

public import MandelbrotArea.SurgeryCompanionCoverage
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
# Every component has a nearby earlier companion or a bounded-period step toward the parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Companion

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α : ℝ}


public theorem move (s : c ∉ attracting) (H : ↑components)
    (l : jac H^2*volume.real H.val < 2*π) :
    ∃ G : ↑components, dist (central H).val (central G).val * jac H ≤ 4 ∧
      dist c (central G).val + 1/(32768*jac H) ≤ dist c (central H).val ∧
      period G ≤ 8*10^20*period H := by
  have j := jac_pos H
  rcases Parabola.area_or_step s H (by positivity : 0 < 2 / jac H) with y|⟨G,v⟩
  · rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at y
    linarith only [l,y]
  refine ⟨G,?_,?_,?_⟩
  · have h := v.displacement
    rw [← mul_div_assoc,le_div_iff₀ j] at h
    linarith only [h]
  · apply le_trans _ v.gain
    apply add_le_add_right
    have b := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/4:ℝ)) (Edge.scales H).1 2
    field_simp
    linarith only [b]
  have h := v.period_bound
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ j] at h
  have k := mul_le_mul_of_nonneg_left (Edge.scales H).1
    (Nat.cast_nonneg (α:=ℝ) (period G))
  have f : (period G:ℝ) ≤ 8*10^20 * period H := by linarith only [h,k]
  exact_mod_cast f

public theorem alternative :
    ∃ A : ℝ, 0 < A ∧ ∀ c : ℂ, c ∉ attracting → ∀ H : ↑components,
      (∃ G : ↑components, G ≠ H ∧ period G ≤ period H ∧
        dist (central G).val (central H).val * jac H < A) ∨
      ∃ G : ↑components, dist (central H).val (central G).val * jac H ≤ 4 ∧
        dist c (central G).val + 1/(32768*jac H) ≤ dist c (central H).val ∧
        period G ≤ 8*10^20*period H := by
  obtain ⟨A,p,e⟩ := shape
  exact ⟨A,p,fun c s H ↦ (le_or_gt (2*π) (jac H^2 * volume.real H.val)).imp
    (e H) (move s H)⟩

end Companion

end
end MandelbrotArea.Periods.Surgery
