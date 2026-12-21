module

public import MandelbrotArea.SurgeryFunctionalMeans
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
# Derivative transfer preserves the weighted cumulative cost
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

/-- The derivative-weighted shift, with the missing index assigned zero. -/
@[expose] public def transfer (c : ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | i+1 => 2 * critical i c * a i

public theorem transfer_limit (s : InfiniteReturns c) (v : Limited a) :
    Limited (transfer c a) := by
  obtain ⟨R,h,u⟩ := v
  refine ⟨4*R,by positivity,fun i ↦ ?_⟩
  cases i with
  | zero => rw [transfer,norm_zero]; positivity
  | succ i =>
    rw [transfer,norm_mul,norm_mul,Complex.norm_two]
    apply mul_le_mul _ (u i) (norm_nonneg _) (by norm_num)
    linarith only [critical_bound s.exceptional_mem.1 i]

public lemma transferred (s : InfiniteReturns c) (a : ℕ → ℂ) (i : ℕ) :
    (dyn c (i+1))⁻¹ * transfer c a (i+1) = (dyn c i)⁻¹ * a i := by
  have u := s.no_center i
  have v := s.nonzero i
  rw [dyn_succ,transfer]
  field_simp

public lemma cost_step (s : InfiniteReturns c) (a : ℕ → ℂ) (n : ℕ) :
    costSum c (transfer c a) (n+1) = costSum c a n := by
  rw [costSum,costSum,Finset.sum_range_succ',transfer,norm_zero,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [norm_mul,norm_inv,mul_comm] using congrArg norm (transferred s a i)
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
