module

public import MandelbrotArea.SurgeryVariationUnique
public import MandelbrotArea.PerturbBlock
public import MandelbrotArea.InverseChart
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

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# An explicit family with the prescribed first variation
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

variable {a₀ x₀ y₀ u v y₁ z₁ : ℂ} {α₀ β₀ : ℂ → ℂ}
  {D : ℂ × ℂ × ℂ → ℂ × ℂ}
/-- The polynomial perturbation for a polynomial test is exactly
z²+a+t f(z²+c), with the unperturbed reference c held fixed. -/
@[expose] public def changeMap (c : ℂ) (f : ℂ → ℂ) (t a z : ℂ) :=
  quad a z + t*f (quad c z)

/-- Orbit and multiplier of the perturbed map. -/
@[expose] public def packet (c : ℂ) (f : ℂ → ℂ) (t a x : ℂ) : ℕ → ℂ × ℂ
  | 0 => (x,1)
  | n+1 =>
    let w := packet c f t a x n
    (changeMap c f t a w.1, (2*w.1 + t*(deriv f (quad c w.1)*(2*w.1)))*w.2)

public lemma origin_packet (c : ℂ) (f : ℂ → ℂ) (x y : ℂ) (n : ℕ) :
    packet c f 0 y x n = orbit y x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packet,ih,orbit]
    simp [changeMap,quad]

public lemma origin_phase (c : ℂ) (f : ℂ → ℂ) (x : ℂ) (n : ℕ) :
    (packet c f 0 c x n).1 = point c x n := by
  rw [origin_packet]
  exact (state _ _ _).1

public lemma origin_weight (c : ℂ) (f : ℂ → ℂ) (x : ℂ) (n : ℕ) :
    (packet c f 0 c x n).2 = mulAt c x n := by rw [origin_packet]; rfl

public lemma phase_packet (c : ℂ) (f : ℂ → ℂ) (t y x : ℂ) (n : ℕ) :
    (packet c f t y x n).1 = (changeMap c f t y)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packet,iterate_succ_apply']; dsimp only; rw [ih]
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
