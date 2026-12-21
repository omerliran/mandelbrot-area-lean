module

public import MandelbrotArea.SurgerySharpAffine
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
# The optimal constant bounds the disk discrepancy and every response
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

public theorem sharp_disks (s : InfiniteReturns c)
    (v : Level c q U V) (p : IsPrimitiveRoot t q) (z : ℕ → ℂ) {r : ℕ → ℝ}
    (a : ∀ j, 0 < r j) (b : ∀ i, ‖critical i c - z (i%q)‖ ≤ r (i%q)) :
    optimalCost c * diskCost c t q z r ≤ 1 := by
  choose u w d f using fun j ↦ Spectrum.select (profile c t q j) (location c t q j) (z j) (a j)
  have G := affine_sharp s v p (a:=u) (b:=w) (fun i ↦ f _ _ (b i))
  simpa only [Spectrum.test,d,diskCost] using G

public theorem sharp_response (s : InfiniteReturns c)
    (v : Level c q U V) (p : IsPrimitiveRoot t q) (k : ℕ) :
    optimalCost c * ‖response c (t^k)‖ ≤ 1 := by
  apply le_trans _ (sharp_variation s v p)
  apply mul_le_mul_of_nonneg_left _ (optimal_range c).1
  rw [← Spectrum.value p v.pos c k]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_pow,p.norm'_eq_one v.pos.ne',one_pow,mul_one,
    Spectrum.variation,le_refl]
end Sharp
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
