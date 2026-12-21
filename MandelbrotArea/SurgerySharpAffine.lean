module

public import MandelbrotArea.SurgerySharpDual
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
# An unconditional bound involving the periodic data and the optimal cost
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

public theorem affine_sharp (s : InfiniteReturns c)
    (v : Level c q U V) (p : IsPrimitiveRoot t q)
    (g : ∀ i, ‖a (i%q) + b (i%q)*critical i c‖ ≤ 1) :
    optimalCost c * Spectrum.test c t q a b ≤ 1 := by
  rcases (optimal_range c).1.eq_or_lt with d|d
  · rw [← d,zero_mul]; exact zero_le_one
  obtain ⟨N,S,w⟩ := exists_tight s d
  have e := half_pos d
  have h := w.base
  apply le_of_tendsto ((target_limit c).mul (tendsto_finsetSum (Finset.range q) fun j m ↦
    (((Spectrum.coefficient s e h v p (Finset.mem_range.mp m)).const_mul (a j)).add
      ((located s e h v p (Finset.mem_range.mp m)).const_mul (b j))).norm))
  filter_upwards with n
  simp only [← mul_div_assoc,← add_div,norm_div,← Finset.sum_div]
  rw [div_le_one (norm_pos_iff.mpr (nonzero e h n))]
  apply le_trans _ (w.large n).le
  apply mul_le_mul_of_nonneg_left _ (e.le.trans (target_range d n).1)
  refine (Finset.sum_le_sum ?_).trans_eq (group v.pos (fun i ↦ ‖dyn c i‖⁻¹))
  intro j _
  apply affine_norm (h.separate n)
  rintro i rfl
  exact g i

public theorem sharp_variation (s : InfiniteReturns c)
    (v : Level c q U V) (p : IsPrimitiveRoot t q) :
    optimalCost c * Spectrum.variation c t q ≤ 1 := by
  simpa only [Spectrum.test,Spectrum.variation,Pi.one_apply,Pi.zero_apply,one_mul,zero_mul,add_zero]
    using affine_sharp (a:=1) (b:=0) s v p (by simp)
end Sharp
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
