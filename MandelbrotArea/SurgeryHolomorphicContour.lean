module

public import MandelbrotArea.SurgeryHolomorphicSymmetry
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
# Divided differences along the critical orbit and continuity at exterior targets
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
variable {f g : ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Apply a divided difference after the dynamical map. The value at zero is zero. -/
@[expose] public def advance (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  (2*z)⁻¹ * (f (quad c z) - f c)

@[expose] public def row (c : ℂ) (f : ℂ → ℂ) (n i : ℕ) :=
  (advance c)^[n] f (critical i c)

public lemma row_zero (c : ℂ) (f : ℂ → ℂ) (i : ℕ) :
    row c f 0 i = f (critical i c) := rfl

public lemma row_succ (c : ℂ) (f : ℂ → ℂ) (n i : ℕ) :
    row c f (n+1) i =
    (2*critical i c)⁻¹ * (row c f n (i+1)-row c f n 0) := by
  simp only [row,iterate_succ_apply',advance,critical_eq,iterate_zero_apply]

public lemma relation (c : ℂ) (f : ℂ → ℂ) (n i : ℕ) :
    row c f n (i+1) - row c f n 0 = 2*critical i c * row c f (n+1) i := by
  by_cases h : critical i c = 0
  · have l : critical (i+1) c = critical 0 c := by
      rw [critical_eq,iterate_succ_apply',← critical_eq,h,critical_eq,iterate_zero_apply]
      simp [quad]
    rw [h,mul_zero,zero_mul,row,l]
    exact sub_self _
  rw [row_succ,mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero h)]

public lemma radius (h : w ∈ sphere (0:ℂ) 5) : ‖w‖=5 := by
  simpa only [mem_sphere,dist_zero_right] using h

public lemma continuous_charge (s : c ∈ M) (n i : ℕ) :
    ContinuousOn (fun w ↦ charge c w n i) (sphere 0 5) := by
  induction n generalizing i with
  | zero =>
    simp only [charge_zero]
    refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
    intro w h
    exact sub_ne_zero.mpr fun l ↦ by
      have p := radius h
      change w = _ at l
      rw [l] at p
      linarith only [p,critical_bound s i]
  | succ n ih =>
    exact (continuousOn_const.mul ((ih (i+1)).sub (ih 0))).congr fun _ h ↦
      next_charge s (radius h).ge n i
end HolomorphicTests
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
