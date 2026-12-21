module

public import MandelbrotArea.SurgeryFourierProject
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
# The first postcritical moment telescopes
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


namespace Spectrum
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- The same phase weights tested on the postcritical position. -/
@[expose] public def moment (c t : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, t^i * (critical i c * (dyn c i)⁻¹)

@[expose] public def edge (c t : ℂ) : ℕ → ℂ
  | 0 => 0
  | i+1 => t^(i+1) * (critical i c * (dyn c i)⁻¹)

public lemma previous (s : InfiniteReturns c) (t : ℂ) (n : ℕ) :
    2*(critical n c-c) * (t^n * (dyn c n)⁻¹) = edge c t n := by
  cases n with
  | zero => simp [critical,edge]
  | succ n =>
    have u := s.nonzero n
    have v := s.no_center n
    rw [critical,add_sub_cancel_right,dyn_succ,edge]
    field_simp

public theorem telescope (s : InfiniteReturns c) (t : ℂ) (n : ℕ) :
    (2-t)*moment c t n - 2*c*twisted c t n = -edge c t n := by
  induction n with
  | zero => simp [moment,twisted,edge]
  | succ n ih =>
    rw [moment,Finset.sum_range_succ,twisted,Finset.sum_range_succ,weightedTerm,edge]
    unfold moment twisted at ih
    rw [pow_succ]
    linear_combination ih + previous s t n

public lemma edge_bound (s : InfiniteReturns c) (b : ‖t‖ = 1) (n : ℕ) :
    ‖edge c t n‖ ≤ 2*endpoint c n := by
  cases n with
  | zero => simp [edge,endpoint]
  | succ n =>
    rw [edge,norm_mul,norm_pow,b,one_pow,one_mul,norm_mul,norm_inv,endpoint]
    exact mul_le_mul_of_nonneg_right (critical_bound s.exceptional_mem.1 _) (by positivity)
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
