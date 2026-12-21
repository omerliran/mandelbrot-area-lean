module

public import MandelbrotArea.SurgeryIntervalVertex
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
# The convolution law for disjoint selections and its boundary error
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


public theorem move (s : InfiniteReturns c) (F : Finset (ℕ × ℕ)) (j : ℕ) :
    ‖shifted c F j - shifted c F 0‖ ≤ 5^j * ∑ l ∈ F, ends c l := by
  rw [shifted,shifted,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro l _
  rw [← mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (direction_norm _)).trans
  simp only [sectionSum,Nat.sub_zero,ends,mul_add]
  rw [sub_sub_sub_comm,add_comm]
  exact (norm_sub_le _ _).trans (add_le_add (vertex s _ _) (vertex s _ _))

public theorem identity (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) (F : Finset (ℕ × ℕ)) :
    HasSum (fun j ↦ multiplier c t j * shifted c F j) (sample c t F) := by
  have r (l : ℕ × ℕ) (_ : l ∈ F) :=
    ((padded s v b h l.2).sub (padded s v b h l.1)).mul_left (tilt c l)
  refine (hasSum_sum r).congr_fun fun j ↦ ?_
  rw [shifted,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sectionSum,← mul_sub,mul_left_comm]
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
