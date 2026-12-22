module

public import MandelbrotArea.SurgeryMeanReturnScales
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
# A converse with universal constants and no known period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public lemma radius_le (e : c ∉ attracting) (H : ↑components) :
    1/(32*jac H) ≤ dist (central H).val c := by
  have t : c ∉ H.val := fun v ↦ e (by
    rw [← components_cover]; exact mem_iUnion.mpr ⟨H,v⟩)
  have h : c ∉ ball (central H).val (1/(4*jac H)) := fun v ↦ t ((center_estimate H).1 v)
  rw [mem_ball,not_lt,dist_comm] at h
  have p := jac_pos H
  exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans h

public theorem of_scores (e : c ∉ attracting) (p : 0 < C)
    (h : {H : ↑components | score c H ≤ C}.Infinite) :
    Scales c (fun x R n ↦ 0 < n ∧ Signal x R n ∧
      ∀ k : ℕ, ∀ z ∈ ball x (2*R), ‖dyn z (n*k)‖ ≤ 64) := by
  refine ⟨32*√C+1,by positivity,fun ε w ↦ ?_⟩
  obtain ⟨H,v,k⟩ := Copies.scores_near p h w
  let R := 1/(32*jac H)
  have j := jac_pos H
  have l : 0 < R := by unfold R; positivity
  have u : R * jac H = 1/32 := by unfold R; field_simp
  obtain ⟨x,d,a,b⟩ := promise H l u
  refine ⟨x,R,period H,l,(radius_le e H).trans_lt k,?_,period_pos H,a,b⟩
  have m : dist c (central H).val * jac H ≤ √C := Real.le_sqrt_of_sq_le v
  have q : dist c (central H).val ≤ 32*√C*R := by
    apply le_of_mul_le_mul_right _ j
    rw [mul_assoc _ R,u]
    linarith
  linarith [dist_triangle_right c x (central H).val]

public theorem equivalence (e : c ∉ attracting) :
    Scales c (fun x R n ↦ Signal x R n ∧ Budget x R n 24) ↔
      ∃ C : ℝ, 0 < C ∧ {H : ↑components | score c H ≤ C}.Infinite := by
  refine ⟨scores (fun v ↦ e (centers_subset v)),?_⟩
  rintro ⟨_,p,h⟩
  exact (of_scores e p h).mono fun _ _ _ t g ↦
    ⟨g.2.1,budget_of_multiples t g.1 g.2.2⟩
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
