module

public import MandelbrotArea.SurgeryCauchyForest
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
# A uniform bound for iterated transfers of moving Cauchy kernels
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

/-- Evaluate the n-th transfer of the Cauchy kernel with pole at Pᵢ. -/
@[expose] public def charge (c w : ℂ) (n i : ℕ) :=
  ∑ x ∈ nodes c w n, (mulAt c x n)⁻¹^2 * (x-critical i c)⁻¹

public lemma charge_zero (c w : ℂ) (i : ℕ) : charge c w 0 i = (w-critical i c)⁻¹ := by
  simp [charge,nodes,mulAt,orbit]

public lemma one_cost (c w : ℂ) (n i : ℕ) : ‖charge c w n i‖ ≤
    64 * ∑ x ∈ nodes c w n, (room c n x)^2 / dist (critical i c) x := by
  rw [charge,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
  rw [norm_mul,norm_pow,norm_inv,norm_inv,dist_comm,dist_eq_norm,room]
  ring

public theorem total (s : c ∈ M) (a : 5 ≤ ‖w‖) (J : Finset ℕ) (i : ℕ) :
    ∑ n ∈ J, ‖charge c w n i‖ ≤ 1024 * (2+‖w‖) := by
  apply le_trans (Finset.sum_le_sum (fun n _ ↦ one_cost c w n i))
  rw [← Finset.mul_sum]
  linarith only [budget s a J i]

public theorem converges (s : c ∈ M) (a : 5 ≤ ‖w‖) (i : ℕ) :
    Summable (fun n ↦ ‖charge c w n i‖) :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (fun n ↦ total s a n i)

public lemma charge_limited (s : c ∈ M) (a : 5 ≤ ‖w‖) (n : ℕ) :
    Obstruction.Limited (charge c w n) := by
  refine ⟨1024 * (2+‖w‖),by positivity,fun i ↦ ?_⟩
  simpa using total s a {n} i
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
