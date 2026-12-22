module

public import MandelbrotArea.SurgeryEnergyTotal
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

import Ray.Misc.Complex

import Mathlib.Analysis.Calculus.Deriv.Prod

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pointwise time energy at every attracting parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace TimeEnergy
open Real (circleAverage)
open Perturbation Hybrid
open AtlasMotion
open scoped ENNReal
open MandelbrotArea.Faber
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
public lemma disk_energy (A : Atlas T) (p : 0 ≤ R) (q : R < 1)
    (v : 0 < s) (a : closedBall c s ⊆ attracting) :
    energy A R c ≤ (4/s)^2 := by
  have m := a (mem_closedBall_self v.le)
  refine Real.circleAverage_mono_on_of_le_circle ?_ ?_
  · exact (((slope_time A m).continuousOn.mono (sphere_subset_ball q)).norm.pow 2).circleIntegrable p
  intro e b
  rw [abs_of_nonneg p] at b
  have y := mem_ball_zero_iff.mp (sphere_subset_ball q b)
  exact pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le v
    ((AtlasMotion.slice A y).differentiableOn.diffContOnCl_ball a)
    (fun _ h ↦ size A y (a (sphere_subset_closedBall h)))) 2

public theorem row_summable (A : Atlas T) (m : c ∈ attracting) :
    Summable (fun n ↦ ‖row A n c‖^2) := by
  obtain ⟨s,v,a⟩ := nhds_basis_closedBall.mem_iff.mp (attracting_open.mem_nhds m)
  refine summable_of_sum_le (c:=(4/s)^2) (fun _ ↦ sq_nonneg _) (fun J ↦ ?_)
  have d (n : ℕ) : Tendsto (fun R : ℝ ↦ ‖row A n c‖^2 * (R^2)^n)
      (𝓝[<] 1) (𝓝 (‖row A n c‖^2)) := by
    have t : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_pow,mul_one] using (((t.pow 2).pow n).const_mul (‖row A n c‖^2))
  refine le_of_tendsto (tendsto_finsetSum J (fun n _ ↦ d n)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with R q p
  have u := le_of_lt (mem_Ioi.mp p)
  have h := Dynamical.norm_disk (slope_time A m) u q
  exact ((h.summable.sum_le_tsum J (fun i _ ↦ by positivity)).trans_eq h.tsum_eq).trans
    (disk_energy A u q v a)
end TimeEnergy

end
end MandelbrotArea.Periods.Surgery
