module

public import MandelbrotArea.SurgeryIsolatedRepeat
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
# Equivalence of dyadic tests and bounded scores
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Isolated
open MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public theorem Repeat.scores (e : c ∉ centers) (h : Repeat c) :
    ∃ C : ℝ, 0 < C ∧ {H : ↑components | score c H ≤ C}.Infinite := by
  obtain ⟨w,l⟩ := h
  let B := 2+‖point w‖
  have b : 0 < B := by unfold B; positivity
  let C := (B*86)^2
  refine ⟨C,by unfold C; positivity,?_⟩
  intro f
  have v : c ∉ (fun H : ↑components ↦ (central H).val) '' {H | score c H ≤ C} := by
    rintro ⟨H,_,rfl⟩
    exact e (central H).property
  obtain ⟨ε,p,u⟩ := Metric.mem_nhds_iff.mp
    ((f.image (fun H ↦ (central H).val)).isClosed.isOpen_compl.mem_nhds v)
  obtain ⟨j,⟨n,t⟩,d⟩ := (l.and_eventually
    (step_limit.eventually (gt_mem_nhds (show 0 < ε/B by positivity)))).exists
  obtain ⟨H,_,q,r⟩ := t.component (step_pos j)
  have k : dist c (central H).val ≤ B*step j := by
    unfold B
    linarith [aperture c (step_pos j) w,
      dist_triangle c (place c (step j) w) (central H).val]
  refine u (a:=(central H).val) ?_ ⟨H,?_,rfl⟩
  · rw [mem_ball,dist_comm]
    rw [mul_comm] at k
    exact k.trans_lt ((lt_div_iff₀ b).mp d)
  · exact pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le)
      ((mul_le_mul_of_nonneg_right k (jac_pos H).le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left r b.le)) 2

public theorem Repeat.coverage (e : c ∉ centers) (h : Repeat c) : Ample c := by
  obtain ⟨_,v,u⟩ := h.scores e
  exact infinite_scores v u

public theorem equivalent (e : c ∉ attracting) :
    Repeat c ↔ ∃ C : ℝ, 0 < C ∧ {H : ↑components | score c H ≤ C}.Infinite := by
  refine ⟨Repeat.scores (fun v ↦ e (centers_subset v)),?_⟩
  rintro ⟨_,p,t⟩
  exact repeat_of_scores e p t
end Isolated

end
end MandelbrotArea.Periods.Surgery
