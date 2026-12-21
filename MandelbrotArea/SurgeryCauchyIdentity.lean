module

public import MandelbrotArea.SurgeryCauchyResponse
public import MandelbrotArea.SurgeryCauchyStep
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
# A bounded solution of the Cauchy kernel cohomological equation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public lemma decompose (s : c ∈ M) (a : 5 ≤ ‖w‖)
    (p : Obstruction.Limited b) (i : ℕ) :
    b i * (w-critical i c)⁻¹ + correct c w b i =
      output c w b i + Obstruction.transfer c (correct c w b) i := by
  obtain ⟨B,_,h⟩ := p
  have g := absolute s a h i i
  have j : (∑' n, b (i+n) * charge c w n i) =
      b i * (w-critical i c)⁻¹ + correct c w b i := by
    rw [g.tsum_eq_zero_add,Nat.add_zero,charge_zero]
    rfl
  rw [← j]
  cases i with
  | zero => rw [Obstruction.transfer,add_zero]; rfl
  | succ i =>
    rw [Obstruction.transfer,← sub_eq_iff_eq_add',output,
      ← g.tsum_sub (absolute s a h _ 0),correct,← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_sub,shifted s a,show i+1+n=i+(n+1) by omega]
    ring

/-- Apply any bounded invariant functional to a time-dependent kernel. -/
public theorem law {L : Dual} (s : c ∈ M) (a : 5 ≤ ‖w‖) (v : Invariant c δ L)
    (p : Obstruction.Limited b) :
    L (fun i ↦ b i * (w-critical i c)⁻¹) = L (output c w b) := by
  have h : (fun i ↦ b i * (w-critical i c)⁻¹) + correct c w b =
      output c w b + Obstruction.transfer c (correct c w b) := funext (decompose s a p)
  have y := congrArg L h
  rwa [map_add,map_add,v.fixed (correct_limited s a p),add_left_inj] at y
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
