module

public import MandelbrotArea.SurgerySharpLimit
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
# Attainment of the optimal constant in the dual bound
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

open Obstruction

public theorem normalize (h : Separate (n+1) F) (a : ℕ → ℂ) (c : ℂ)
    (v : shifted c F 0 ≠ 0) :
    ‖action c F n a‖ * (‖shifted c F 0‖ / Renorm.weights c n) ≤
      costSum c a n / Renorm.weights c n := by
  rw [action,norm_div,← mul_div_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr v)]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (weights_pos _ _).le
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,norm_mul,norm_inv,mul_comm _ ‖a i‖]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) (mask_le c h _)) (norm_nonneg _)

public theorem optimal_law (s : InfiniteReturns c) (e : 0 < optimalCost c) (h : Tight c N S)
    {L : Dual} (v : Realizes c N S L) : Invariant c (optimalCost c) L := by
  have d := law s (half_pos e) h.base v
  refine ⟨d.one,d.fixed,?_⟩
  intro a R _ b
  rw [le_div_iff₀ e]
  apply le_of_tendsto ((v a ⟨R,b⟩).norm.mul ((sharp s h).mono_left (Ultrafilter.of_le _)))
  filter_upwards [(h.base.late.eventually b).filter_mono (Ultrafilter.of_le _)] with i u
  exact (normalize (h.base.separate i) a c (nonzero (half_pos e) h.base i)).trans
    ((div_le_iff₀ (weights_pos c (N i))).mpr u)
end Sharp
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
