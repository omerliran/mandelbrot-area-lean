module

public import MandelbrotArea.SurgeryHolomorphicSharp
public import MandelbrotArea.SurgeryHolomorphicScalar
public import MandelbrotArea.JuliaPotential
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
# A two-scale estimate for changes of pole
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response


variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding

open Obstruction MandelbrotArea.Univalent
open Renorm.Julia
open ExteriorKernel
open HolomorphicTests
namespace KernelModulus
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Near the pole use the kernel itself, farther out use its derivative. -/
@[expose] public def price (δ r : ℝ) := min r⁻¹ (δ / r^2)

public lemma price_pos (e : 0 ≤ δ) (h : 0 < r) : 0 ≤ price δ r :=
  le_min (by positivity) (by positivity)

public lemma compare (p : x ≠ 0) (h : y ≠ 0) (e : ‖x-y‖ ≤ δ)
    (r : ‖x‖ ≤ ‖y‖) : ‖x⁻¹-y⁻¹‖ ≤ 2 * price δ ‖x‖ := by
  have a := norm_pos_iff.mpr p
  have b := norm_pos_iff.mpr h
  have d := (norm_nonneg _).trans e
  rw [price,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · have g := norm_sub_le x⁻¹ y⁻¹
    rw [norm_inv,norm_inv] at g
    linarith only [g,one_div_le_one_div_of_le a r,one_div ‖x‖,one_div ‖y‖]
  · rw [inv_sub_inv p h,norm_div,norm_mul,← norm_neg,neg_sub]
    apply le_trans _ (show δ / ‖x‖^2 ≤ 2 * (δ / ‖x‖^2) by
      linarith only [show 0 ≤ δ / ‖x‖^2 by positivity])
    exact (div_le_div_of_nonneg_right e (by positivity)).trans
      (div_le_div_of_nonneg_left d (by positivity)
        (by simpa only [sq] using mul_le_mul_of_nonneg_left r a.le))

public theorem cost (e : dist x y ≤ δ) (p : z ≠ x) (h : z ≠ y) :
    ‖(z-x)⁻¹-(z-y)⁻¹‖ ≤ 2 * (price δ (dist x z) + price δ (dist y z)) := by
  rw [dist_comm x z,dist_comm y z,dist_eq_norm,dist_eq_norm]
  have a : ‖z-x-(z-y)‖ ≤ δ := by
    rwa [show z-x-(z-y)=y-x by ring,← dist_eq_norm,dist_comm]
  have b := (dist_nonneg).trans e
  have c := price_pos b (norm_pos_iff.mpr (sub_ne_zero.mpr p))
  have d := price_pos b (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  rcases le_total ‖z-x‖ ‖z-y‖ with t|t
  · linarith only [d,compare (sub_ne_zero.mpr p) (sub_ne_zero.mpr h) a t]
  rw [norm_sub_rev] at a ⊢
  linarith only [c,compare (sub_ne_zero.mpr h) (sub_ne_zero.mpr p) a t]
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
