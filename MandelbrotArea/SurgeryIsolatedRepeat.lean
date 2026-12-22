module

public import MandelbrotArea.SurgeryIsolatedStep
public import MandelbrotArea.SurgeryIsolatedNet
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
# One bounded integer offset repeats at arbitrarily fine scales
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
/-- A single integer offset, fixed even as j grows. All polynomial
observations at level j are made at a single dyadic point. -/
@[expose] public def Repeat (c : ℂ) :=
  ∃ w : ℤ × ℤ, ∃ᶠ j : ℕ in atTop, ∃ n : ℕ, Trial (place c (step j) w) (step j) n

public theorem repeat_of_scores (e : c ∉ attracting) (p : 0 < C)
    (h : {H : ↑components | score c H ≤ C}.Infinite) : Repeat c := by
  obtain ⟨D,t⟩ := fixed_grid (80*√C)
  have g : ∃ᶠ j : ℕ in atTop, ∃ w ∈ D, ∃ n : ℕ, Trial (place c (step j) w) (step j) n := by
    apply frequently_atTop.mpr
    intro i
    obtain ⟨H,v,l⟩ := Copies.scores_near p h (step_pos i)
    obtain ⟨j,y,m,u⟩ := choose e v l
    obtain ⟨w,k,r⟩ := t _ _ _ (step_pos j) u
    exact ⟨j,y,w,k,_,region H (step_pos j) m r⟩
  obtain ⟨w,_,l⟩ := D.finite_toSet.frequently_exists.mp g
  exact ⟨w,l⟩
end Isolated

end
end MandelbrotArea.Periods.Surgery
