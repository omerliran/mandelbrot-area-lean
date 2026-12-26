module

public import MandelbrotArea.PhysicalRoomRadii
public import MandelbrotArea.PhysicalRoomScale
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Normalized bounds from physical return geometry
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {d₀ α C R a₀ : ℝ}

/-- The conformal radii and normalized scale are controlled by the two
Euclidean constants alone. -/
public theorem Room.normalized (h : Room α C m x K U V)
    (p : 0 < α) (q : 0 < C) (g : (quad x)^[m+1] 0 ∈ K) (a : Frame m x ψ φ)
    (u : physical m x '' (ψ '' disk) = U) (v : physical m x '' (φ '' disk) = V) :
    α/(4*C) ≤ ‖deriv ψ 0‖ ∧ (α/(4*C))^2 ≤ ‖deriv φ 0‖ ∧
      Metric.diam K * ‖dyn x m‖ ≤ 8*C/α^2 := by
  have d := h.diam q
  have ne := norm_pos_iff.mpr a.ne
  obtain ⟨e,f,i,j⟩ := a.bounds u v (mul_pos p d) (mul_pos q d) h.inside
    (h.gap _ (subset_closure (h.keep g))) h.outside (subset_closure.trans h.base.returnMap.inside)
  rw [a.radius,norm_pow] at i j ⊢
  exact radius_bounds p q (mul_pos d ne) (norm_nonneg _) (by linarith only [e])
    (by linarith only [f]) (by linarith only [i]) (by linarith only [j])

/-- The choice of target coordinates in the normalized frame is
centered at the returning critical value in physical coordinates. -/
public lemma Frame.centered (h : Frame m x ψ φ) :
    (physical m x ∘ φ) 0 = (quad x)^[m+1] 0 := by
  rw [comp_apply,h.first,mark_one,physical,mul_div_cancel_left₀ _ h.ne,zero_start]

public lemma Room.connected (h : Room α C m x K U V) : IsPreconnected (closure U) := by
  obtain ⟨χ,_,e,_⟩ := h.base.returnMap.degree_two
  rw [← e.bij.image_eq]
  exact ((convex_ball (0:ℂ) 1).isPreconnected.image χ e.analytic.continuousOn).closure

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
