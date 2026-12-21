module

public import MandelbrotArea.SurgerySharpTarget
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
# Equal length windows recover the full asymptotic obstruction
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
open Obstruction.Sliding
namespace Sharp
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public theorem exists_tight (s : InfiniteReturns c) (d : 0 < optimalCost c) :
    ∃ N S, Tight c N S := by
  let K := fun i : ℕ ↦ (i:ℝ)+1
  have m (i : ℕ) : 1 ≤ K i := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have u : Tendsto K atTop atTop := tendsto_atTop_mono (f:=fun n : ℕ ↦ (n:ℝ))
    (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose L l N v J j b using fun i ↦ grids s (target_range d i).2
    (zero_le_one.trans (m i)) i
  let S := fun i ↦ grid (L i) (N i) (J i)
  have a (i) : Separate (N i+1) (S i) := separated (Nat.zero_le i |>.trans_lt (l i)) _ _
  have W (i) := cheap s (a i) (m i) ((half_pos d).trans_le (target_range d i).1) (b i)
  refine ⟨N,S,⟨tendsto_atTop_mono (fun i ↦ (v i).le) tendsto_id,a,?_,?_⟩,
    fun i ↦ (W i).1,fun i ↦ ⟨L i,l i,J i,j i,rfl⟩⟩
  · exact fun i ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (target_range d i).1 (weights_pos ..).le) (W i).1
  exact squeeze_zero (fun i ↦ div_nonneg (Finset.sum_nonneg (fun _ _ ↦ ends_nonnegative ..))
    (weights_pos ..).le) (fun i ↦ (W i).2.1) (tendsto_inv_atTop_zero.comp u)
end Sharp
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
