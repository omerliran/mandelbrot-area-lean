module

public import MandelbrotArea.SurgeryTurnRay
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
# Monotonicity of twice the return on a periodic family of rays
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
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
namespace TurningGap
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

@[expose] public def preserves (X Y : ℕ → ℝ) :=
  ∀ k l, X k ≤ X l → Y k ≤ Y l

@[expose] public def reverses (X Y : ℕ → ℝ) :=
  ∀ k l, X k ≤ X l → Y l ≤ Y k

@[expose] public def ordered (X Y : ℕ → ℝ) := preserves X Y ∨ reverses X Y

public lemma transitive {X Y Z : ℕ → ℝ} (a : ordered X Y) (b : ordered Y Z) :
    ordered X Z := by
  rcases a with h|h <;> rcases b with g|g
  · exact Or.inl fun k l p ↦ g k l (h k l p)
  · exact Or.inr fun k l p ↦ g k l (h k l p)
  · exact Or.inr fun k l p ↦ g l k (h k l p)
  exact Or.inl fun k l p ↦ g l k (h k l p)

public lemma ray_order (c u v : ℂ) {X : ℕ → ℝ} (b : ∀ k, 0 ≤ X k) :
    ordered X (fun k ↦ rayStep c u v (X k)) := by
  rcases le_total 0 (conj v * u^2).re with p|p
  · exact Or.inl fun k l g ↦ add_le_add_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b k) g 2) p) _
  exact Or.inr fun k l g ↦ add_le_add_left
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (b k) g 2) p) _

public lemma twice {X : ℕ → ℝ} (h : ordered X (fun k ↦ X (k+1))) :
    preserves X (fun k ↦ X (k+2)) := by
  intro k l p
  rcases h with u|u
  · exact u (k+1) (l+1) (u _ _ p)
  exact u (l+1) (k+1) (u _ _ p)
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
