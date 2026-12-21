module

public import MandelbrotArea.SurgeryFunctionalLinear
public import MandelbrotArea.SurgeryFunctionalTransfer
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
# Evaluating the derivative transfer on a finite interval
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


open Spectrum
namespace Obstruction
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

@[expose] public def prefixTest (c : ℂ) (a : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (dyn c i)⁻¹ * a i

public lemma paired (c : ℂ) (a : ℕ → ℂ) (h : Separate (n+1) F) :
    (∑ i ∈ Finset.range (n+1), mask c F i * (dyn c i)⁻¹ * a i) =
    ∑ l ∈ F, tilt c l * (prefixTest c a l.2 - prefixTest c a l.1) := by
  simp only [mask,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l v ↦ ?_
  have p := h.bounds l v
  rw [prefixTest,prefixTest,← truncate l p.1.le p.2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split <;> simp only [zero_mul,mul_zero,mul_assoc]

public lemma action_one (e : 0 < δ) (h : Witness c δ N S) (n : ℕ) :
    action c (S n) (N n) 1 = 1 := by
  rw [action,paired c _ (h.separate n)]
  have g : (∑ l ∈ S n, tilt c l * (prefixTest c 1 l.2 - prefixTest c 1 l.1)) =
      shifted c (S n) 0 := by
    simp only [prefixTest,Pi.one_apply,mul_one,shifted,sectionSum,Nat.sub_zero,partialSum]
  rw [g,div_self (nonzero e h n)]

public lemma test_gap (s : InfiniteReturns c) (u : ∀ i, ‖a i‖ ≤ R) (n : ℕ) :
    ‖prefixTest c (transfer c a) n - prefixTest c a n‖ ≤ R * endpoint c n := by
  cases n with
  | zero => simp [prefixTest,endpoint]
  | succ i =>
    rw [prefixTest,Finset.sum_range_succ',prefixTest,Finset.sum_range_succ]
    rw [transfer,mul_zero,add_zero]
    simp only [transferred s,sub_add_cancel_left,norm_neg,
      norm_mul,norm_inv,endpoint]
    rw [mul_comm R]
    exact mul_le_mul_of_nonneg_left (u i) (by positivity)
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
