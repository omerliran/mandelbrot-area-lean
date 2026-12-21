module

public import MandelbrotArea.SurgeryCopiesTwo
public import MandelbrotArea.SurgeryEdgeTangent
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Distance control for pointwise limits without inverse convergence
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

/-- Only pointwise convergence on the disk is required. -/
@[expose] public def Limit (K : ℝ) (H : ℂ ≃ₜ ℂ) : Prop :=
  ∃ g : ℕ → ℂ ≃ₜ ℂ, (∀ i, Smooth K (g i)) ∧
    ∀ z ∈ ball (0:ℂ) 4, Tendsto (fun i ↦ g i z) atTop (𝓝 (H z))

public lemma Limit.two (s : Limit K H) (p : ‖x‖ ≤ 5/2) (q : ‖y‖ = 1/6) :
    dist (H 0) (H x) ≤ factor K * dist (H 0) (H y) := by
  obtain ⟨g,h,v⟩ := s
  have e := v 0 (mem_ball_self (by norm_num))
  exact le_of_tendsto_of_tendsto
    (e.dist (v x (mem_ball_zero_iff.mpr (by linarith))))
    ((e.dist (v y (mem_ball_zero_iff.mpr (by linarith)))).const_mul (factor K))
    (Eventually.of_forall fun i ↦ (h i).two p q.ge)

public lemma Limit.disk (s : Limit K H) (p : ‖x‖ ≤ 5/2)
    (u : MapsTo H (ball (0:ℂ) (1/4)) M) :
    ∃ b : ℝ, 0 < b ∧ ball (H 0) b ⊆ M ∧ dist (H x) (H 0) ≤ factor K * b := by
  obtain ⟨b,v,t,w⟩ := Distortion.reach H (by norm_num : (0:ℝ) < 1/6)
  obtain ⟨y,e,g⟩ := w (1/6) ⟨by norm_num,le_rfl⟩
  refine ⟨b,v,t.trans (u.mono_left (ball_subset_ball (by norm_num))).image_subset,?_⟩
  rw [dist_comm]
  exact (s.two p e).trans (mul_le_mul_of_nonneg_left g (factor_pos K).le)
end Copies
end
end MandelbrotArea.Periods.Surgery
