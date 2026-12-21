module

public import MandelbrotArea.SurgeryCauchyField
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
# A uniform bounded correction for arbitrary time labels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- A one-sided convolution on the time labels. -/
@[expose] public def output (c w : ℂ) (b : ℕ → ℂ) (i : ℕ) :=
  ∑' n : ℕ, b (i+n) * charge c w n 0

/-- A correction depending on the future labels and the present critical mark. -/
@[expose] public def correct (c w : ℂ) (b : ℕ → ℂ) (i : ℕ) :=
  ∑' n : ℕ, b (i+(n+1)) * charge c w (n+1) i

public lemma absolute (s : c ∈ M) (a : 5 ≤ ‖w‖) (p : ∀ i, ‖b i‖ ≤ B) (i j : ℕ) :
    Summable (fun n ↦ b (i+n) * charge c w n j) := by
  apply Summable.of_norm_bounded ((converges s a j).mul_left B)
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (p _) (norm_nonneg _)

public lemma correction (s : c ∈ M) (a : 5 ≤ ‖w‖) (p : ∀ i, ‖b i‖ ≤ B) (i : ℕ) :
    ‖correct c w b i‖ ≤ B * (1024 * (2+‖w‖)) := by
  have h := converges s a i
  have k := (summable_nat_add_iff 1).mpr h
  have v : (∑' n, ‖charge c w n i‖) ≤ 1024 * (2+‖w‖) :=
    h.tsum_le_of_sum_le (fun J ↦ total s a J i)
  have r : 0 ≤ B := (norm_nonneg _).trans (p i)
  have m := ((summable_nat_add_iff 1).mpr (absolute s a p i i)).norm
  refine (norm_tsum_le_tsum_norm m).trans ((m.tsum_le_tsum ?_ (k.mul_left B)).trans ?_)
  · intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (p _) (norm_nonneg _)
  · rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ r
    rw [h.tsum_eq_zero_add] at v
    exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) v

public lemma correct_limited (s : c ∈ M) (a : 5 ≤ ‖w‖)
    (p : Obstruction.Limited b) : Obstruction.Limited (correct c w b) := by
  obtain ⟨B,r,h⟩ := p
  exact ⟨B*(1024*(2+‖w‖)),by positivity,correction s a h⟩
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
