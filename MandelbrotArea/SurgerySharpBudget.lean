module

public import MandelbrotArea.SurgerySharpGrid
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
# All endpoints together cost at most twice the orbit weight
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

public lemma left_ends (c : ℂ) (m n : ℕ) :
    (∑ i ∈ Finset.range n, endpoint c (i+1-m)) =
    ∑ j ∈ Finset.range (n-m), ‖dyn c j‖⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    rcases le_or_gt m n with k|k
    · rw [show n+1-m=n-m+1 by omega,Finset.sum_range_succ,endpoint]
    rw [show n+1-m=0 by omega,show n-m=0 by omega,endpoint,add_zero]

public lemma endpoints (c : ℂ) (m n : ℕ) :
    (∑ i ∈ Finset.range (n+1), ends c (cut m i)) ≤ 2 * Renorm.weights c n := by
  simp only [cut,ends,Finset.sum_add_distrib,left_ends,two_mul,Renorm.weights]
  simp only [endpoint]
  refine add_le_add ?_ le_rfl
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
    (fun _ _ _ ↦ by positivity)

public lemma budget (c : ℂ) (h : 0 ≤ M) (g : 0 < m) (n : ℕ) :
    windows c m n - M * (2*Renorm.weights c n) ≤
      ∑ j ∈ Finset.range m, ∑ l ∈ grid m n j, gain c M l := by
  rw [grid_sum g]
  simp_rw [gain_eq]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (endpoints c m n) h)
end Sharp
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
