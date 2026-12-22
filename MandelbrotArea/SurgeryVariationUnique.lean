module

public import MandelbrotArea.SurgeryVariationDriven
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
# The unique constant-multiplier velocity including superattracting cycles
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

public lemma subtract (c x : ℂ) (f : ℂ → ℂ) (y z v w : ℂ) (n : ℕ) :
    driven c x f y z n - driven c x f v w n = tangent c x (y-v) (z-w) n := by
  induction n with
  | zero => simp [driven,tangent]
  | succ n ih =>
    rw [driven,driven,tangent,← ih]
    apply Prod.ext <;> dsimp only [Prod.fst_sub,Prod.snd_sub] <;> ring

/-- Uniqueness uses regularity of the marked multiplier map, including
the case where the critical point lies on the cycle. -/
public theorem velocity (a : Attracts c x (n+1)) (e : ExactMark c x (n+1))
    (h : DiffContOnCl ℂ f (ball 0 5)) (y z : ℂ) :
    driven c x f y z (n+1) = (z,0) ↔
      y = -HolomorphicTests.scalar c f ∧ z = -phaseField c f x := by
  have v : driven c x f (-HolomorphicTests.scalar c f) (-phaseField c f x) (n+1) =
      (-phaseField c f x,0) := by
    rw [solution a.mem h (Surgery.Hybrid.basin a),e.1,sub_self,zero_mul]
  refine ⟨?_,by rintro ⟨rfl,rfl⟩; exact v⟩
  intro j
  have l := subtract c x f y z (-HolomorphicTests.scalar c f) (-phaseField c f x) (n+1)
  rw [j,v] at l
  let w := (y - -HolomorphicTests.scalar c f, z - -phaseField c f x)
  have k : fderiv ℂ (cycleSystem n) (c,x) w = 0 := by
    rw [tangent_eq]
    unfold w
    dsimp only
    rw [← l]
    simp
  have d := (marked_regular a e).injective (k.trans (map_zero _).symm)
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst d),sub_eq_zero.mp (congrArg Prod.snd d)⟩
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
