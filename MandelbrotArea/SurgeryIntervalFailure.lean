module

public import MandelbrotArea.SurgeryIntervalWitness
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
# If a bounded approximate derivative fails, a sequence of witnesses exists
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


public theorem witness (s : InfiniteReturns c) (h : ¬ Cancellation c) :
    ∃ δ > 0, ∃ N S, Witness c δ N S := by
  unfold Cancellation at h
  push Not at h
  obtain ⟨δ,d,g⟩ := h
  let K := fun i : ℕ ↦ (i:ℝ)+1
  have m (i : ℕ) : 1 ≤ K i := le_add_of_nonneg_left (Nat.cast_nonneg i)
  have u : Tendsto K atTop atTop := tendsto_atTop_mono (f:=fun n : ℕ ↦ (n:ℝ))
    (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose N S a b using fun i ↦ g (K i) (m i)
  have W (i) := cheap s (a i) (m i) d (b i)
  refine ⟨δ,d,N,S,?_,a,fun i ↦ (W i).1,?_⟩
  · refine tendsto_atTop.mpr fun j ↦ ?_
    filter_upwards [u.eventually (eventually_gt_atTop ((4:ℝ)^j * Renorm.weights c j))] with i x
    by_contra! l
    exact x.not_ge ((W i).2.2.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) l.le)
      (weights_mono c l.le) (weights_pos ..).le (by positivity)))
  exact squeeze_zero (fun i ↦ div_nonneg (Finset.sum_nonneg (fun _ _ ↦ ends_nonnegative ..))
    (weights_pos ..).le) (fun i ↦ (W i).2.1) (tendsto_inv_atTop_zero.comp u)
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
