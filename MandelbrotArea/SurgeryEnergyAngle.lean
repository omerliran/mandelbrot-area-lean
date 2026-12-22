module

public import MandelbrotArea.SurgeryAtlasEnergy
public import MandelbrotArea.FaberDynamicalParseval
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

import Ray.Misc.Complex

import Mathlib.Analysis.Calculus.Deriv.Prod

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating the moving Jacobian over time and parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace TimeEnergy
open Real (circleAverage)
open Perturbation Hybrid
open AtlasMotion
open scoped ENNReal
open MandelbrotArea.Faber
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
@[expose] public def along (A : Atlas T) (R : ℝ) (c : ℂ) (θ : ℝ) : ℝ :=
  ‖slopeAt A (circleMap 0 R θ) c‖^2

public lemma disk (p : 0 ≤ R) (q : R < 1) (θ : ℝ) : ‖circleMap 0 R θ‖ < 1 := by
  rwa [norm_circleMap_zero,abs_of_nonneg p]

public lemma along_cont (A : Atlas T) (p : 0 ≤ R) (q : R < 1) :
    ContinuousOn (uncurry (along A R)) (attracting ×ˢ Ioc 0 (2*π)) := by
  have m : Continuous (fun x : ℂ × ℝ ↦ (circleMap 0 R x.2,x.1)) :=
    ((continuous_circleMap _ _).comp continuous_snd).prodMk continuous_fst
  have u : MapsTo (fun x : ℂ × ℝ ↦ (circleMap 0 R x.2,x.1))
      (attracting ×ˢ Ioc 0 (2*π)) (ball (0:ℂ) 1 ×ˢ attracting) :=
    fun x h ↦ ⟨mem_ball_zero_iff.mpr (disk p q _),h.1⟩
  exact ((slope_analytic A).continuousOn.comp m.continuousOn u).norm.pow 2

public lemma along_sum (A : Atlas T) (p : 0 ≤ R) (q : R < 1) :
    (∫⁻ z in attracting, ∫⁻ θ in Ioc 0 (2*π), ENNReal.ofReal (along A R z θ)) ≤
      ENNReal.ofReal (16*π) * ENNReal.ofReal (2*π) := by
  have v : AEMeasurable (uncurry (fun z θ ↦ ENNReal.ofReal (along A R z θ)))
      ((volume.restrict attracting).prod (volume.restrict (Ioc 0 (2*π)))) := by
    rw [Measure.prod_restrict]
    exact (along_cont A p q).aemeasurable
      (attracting_open.measurableSet.prod measurableSet_Ioc) |>.ennreal_ofReal
  rw [lintegral_lintegral_swap v]
  refine (setLIntegral_mono' measurableSet_Ioc (fun θ _ ↦ bound A (disk p q θ))).trans ?_
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero]
end TimeEnergy

end
end MandelbrotArea.Periods.Surgery
