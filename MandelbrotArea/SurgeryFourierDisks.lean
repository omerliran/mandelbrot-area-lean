module

public import MandelbrotArea.SurgeryFourierAffine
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
# Comparing the two moments with the disks of a tower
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

public lemma select (x y z : ℂ) (h : 0 < r) :
    ∃ a b : ℂ, ‖a*x+b*y‖ = max ‖x‖ (‖y-z*x‖/r) ∧
      ∀ P : ℂ, ‖P-z‖ ≤ r → ‖a+b*P‖ ≤ 1 := by
  rcases le_total ‖x‖ (‖y-z*x‖ / r) with t|t
  · refine ⟨-z/r,1/r,?_,fun P u ↦ ?_⟩
    · rw [max_eq_right t,show -z/r*x+1/r*y = (y-z*x)/r by ring,
        norm_div,Complex.norm_real,Real.norm_of_nonneg h.le]
    rw [show -z/r+1/r*P = (P-z)/r by ring,norm_div,Complex.norm_real,
      Real.norm_of_nonneg h.le,div_le_one h]
    exact u
  refine ⟨1,0,?_,fun _ _ ↦ ?_⟩ <;> simp [max_eq_left t]

@[expose] public def diskCost (c t : ℂ) (q : ℕ) (z : ℕ → ℂ) (r : ℕ → ℝ) :=
  ∑ j ∈ Finset.range q, max ‖profile c t q j‖
    (‖location c t q j - z j * profile c t q j‖ / r j)

/-- Shrinking the disks separately is allowed. No rate or geometric
regularity of the return domains is needed. -/
public theorem disks (s : InfiniteReturns c) (e : 0 < δ) (h : Witness c δ N S)
    (v : Level c q U V) (p : IsPrimitiveRoot t q) (z : ℕ → ℂ) {r : ℕ → ℝ}
    (a : ∀ j, 0 < r j) (b : ∀ i, ‖critical i c - z (i%q)‖ ≤ r (i%q)) :
    diskCost c t q z r ≤ 1/δ := by
  choose u w d f using fun j ↦ select (profile c t q j) (location c t q j) (z j) (a j)
  have G := affine s e h v p (a:=u) (b:=w) (fun i ↦ f _ _ (b i))
  simpa only [test,d,diskCost] using G
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
