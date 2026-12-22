module

public import MandelbrotArea.SurgeryHolomorphicLift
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
# Projecting arbitrary analytic families before applying an obstruction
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
open ExteriorKernel
namespace HolomorphicTests
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- The projection formula is exact for every invariant functional. -/
public theorem value {L : Dual} (s : c ∈ M) (h : Family φ B) (v : Invariant c δ L) :
    L (fun i ↦ φ i (critical i c)) = L (project c φ) := by
  have k : (fun i ↦ φ i (critical i c)) + tail c φ =
      project c φ + Obstruction.transfer c (tail c φ) := funext (reduction s h)
  have l : Obstruction.Limited (tail c φ) :=
    ⟨35840 * B,mul_nonneg (by norm_num) h.nonneg,tail_bound s h⟩
  have a := congrArg L k
  rwa [map_add,map_add,v.fixed l,add_left_inj] at a

/-- A holomorphic test on one return class uses only iterated differences at c. -/
@[expose] public def predicted (c t : ℂ) (q j : ℕ) (f : ℂ → ℂ) :=
  ∑ r ∈ Finset.range q, (∑' n : ℕ, if (r+n)%q=j then row c f n 0 else 0) * profile c t q r

public lemma zero (c : ℂ) (n i : ℕ) : row c 0 n i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [row_succ,ih,ih,sub_self,mul_zero]

public lemma single (c : ℂ) (f : ℂ → ℂ) (q j : ℕ) (i : ℕ) :
    project c (fun k ↦ if k%q=j then f else 0) i =
      ∑' n : ℕ, if (i%q+n)%q=j then row c f n 0 else 0 := by
  refine tsum_congr fun n ↦ ?_
  rw [Nat.mod_add_mod]
  by_cases k : (i+n)%q=j <;> simp [k,zero]
end HolomorphicTests
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
