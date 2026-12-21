module

public import MandelbrotArea.SurgeryIntervalMask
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
# Parseval with coefficients supported on the selected intervals
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


public lemma masked (c t : ℂ) (h : Separate (n+1) F) :
    sample c t F =
    ∑ i ∈ Finset.range (n+1), t^i * (mask c F i * (dyn c i)⁻¹) := by
  simp only [sample,mask,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.range (n+1))]
  refine Finset.sum_congr rfl fun l v ↦ ?_
  have p := h.bounds l v
  rw [twisted,twisted,← truncate l p.1.le p.2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split <;> simp [weightedTerm,mul_left_comm]

public lemma moments (p : 0 < q) (b : IsPrimitiveRoot t q) (c : ℂ) (h : Separate (n+1) F) :
    (∑ k ∈ Finset.range q, ‖sample c (t^k) F‖^2) =
    q * ∑ j ∈ Finset.range q, ‖part (fun i ↦ mask c F i * (dyn c i)⁻¹) n q j‖^2 := by
  have a (k) := combine p b (fun i ↦ mask c F i * (dyn c i)⁻¹) n k
  simp_rw [fun k ↦ masked c (t^k) h,a,parseval b]
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
