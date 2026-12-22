module

public import MandelbrotArea.SurgeryResponseSeries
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

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Absolute bounds for the derivative series on interior disks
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
open KernelModulus
namespace TestResponse
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

variable {P : ℂ → ℕ → ℂ → ℂ} {T : ℂ → ℂ → ℂ} {Y : ℕ → ℂ → ℂ}
  {ι : Type} {Z : ι → ℂ → ℂ}
/-- A single Cauchy estimate after aligning derivative phases controls
the sum of absolute derivatives, with no loss in the number of tests. -/
public theorem Tests.derivative_sum (h : Tests P B U) (i : ℕ)
    (p : 0 < R) (m : closedBall c R ⊆ U) (J : Finset ℕ) :
    ∑ n ∈ J, ‖deriv (term P i n) c‖ ≤ 35840 * B/R := by
  let y := fun n ↦ direction (deriv (term P i n) c)
  let f := fun z ↦ ∑ n ∈ J, y n * term P i n z
  have d : AnalyticOnNhd ℂ f U := by
    intro z e
    exact J.analyticAt_fun_sum fun n _ ↦ analyticAt_const.mul (h.row i n z e)
  have b : ∀ z ∈ sphere c R, ‖f z‖ ≤ 35840*B := by
    intro z j
    refine (norm_sum_le _ _).trans (le_trans ?_ (h.absolute i (m (sphere_subset_closedBall j)) J))
    apply Finset.sum_le_sum
    intro n _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (direction_norm _)
  have k := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p
    (d.differentiableOn.diffContOnCl_ball m) b
  have w : c ∈ U := m (mem_closedBall_self p.le)
  have a : deriv f c = ∑ n ∈ J, y n * deriv (term P i n) c :=
    (HasDerivAt.fun_sum (u:=J) (fun n _ ↦
      (h.row i n c w).differentiableAt.hasDerivAt.const_mul (y n))).deriv
  rw [a] at k
  simp only [y,direction_eq,← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at k
  exact k

public theorem Tests.total (h : Tests P B U) (i : ℕ)
    (p : 0 < R) (m : closedBall c R ⊆ U) :
    ∑' n, ‖deriv (term P i n) c‖ ≤ 35840 * B/R :=
  ((h.differentiate i (m (mem_closedBall_self p.le))).summable.norm).tsum_le_of_sum_le
    (h.derivative_sum i p m)
end TestResponse
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
