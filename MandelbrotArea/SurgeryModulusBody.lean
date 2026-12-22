module

public import MandelbrotArea.SurgeryModulusMin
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
# Moving the Cauchy pole throughout the filled Julia set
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

public lemma contains (s : c ∈ M) (i : ℕ) : critical i c ∈ body c := by
  intro n
  change ‖(quad c)^[n] (critical i c)‖ ≤ 2
  rw [critical_eq,← iterate_add_apply,← critical_eq]
  exact critical_bound s _

public lemma origin (s : c ∈ M) : (0:ℂ) ∈ body c := by
  intro n
  change ‖(quad c)^[n] 0‖ ≤ 2
  cases n with
  | zero => simp
  | succ n =>
    rw [iterate_succ_apply,show quad c 0 = c by simp [quad],← critical_eq]
    exact critical_bound s _

public lemma forward (p : z ∈ body c) : quad c z ∈ body c :=
  fun n ↦ by
    change ‖(quad c)^[n] (quad c z)‖ ≤ 2
    rw [← iterate_succ_apply]
    exact p _

public lemma distance (s : c ∈ M) (a : 5 ≤ ‖w‖) (p : z ∈ body c)
    (h : x ∈ nodes c w n) : room c n x ≤ dist z x := by
  have d : 2 * room c n x ≤ dist z x := by
    by_contra! t
    exact ExteriorKernel.gap a (p n) (((node_disk s a h).2 z (mem_ball.mpr t)).1)
  linarith only [d,(node_disk s a h).1]

public lemma different (s : c ∈ M) (a : 5 ≤ ‖w‖) (p : z ∈ body c)
    (h : x ∈ nodes c w n) : x ≠ z :=
  (dist_pos.mp ((node_disk s a h).1.trans_le (distance s a p h))).symm

/-- Cauchy transfers for an arbitrary pole in the filled Julia set. -/
@[expose] public def field (c w : ℂ) (n : ℕ) (z : ℂ) :=
  ∑ x ∈ nodes c w n, (mulAt c x n)⁻¹^2 * (x-z)⁻¹

public lemma critical_field (c w : ℂ) (n i : ℕ) :
    field c w n (critical i c) = charge c w n i := rfl

public lemma field_zero (c w z : ℂ) : field c w 0 z = (w-z)⁻¹ := by
  simp [field,nodes,mulAt,orbit]
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
