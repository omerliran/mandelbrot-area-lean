module

public import MandelbrotArea.SurgeryHybridArea
public import MandelbrotArea.JuliaPotential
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

/-!
# Trapping an open neighborhood of an attracting periodic point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Hybrid
open Real (circleAverage)
open NeutralCycle
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- An attracting fixed point of any positive iterate belongs to the
interior of the filled Julia set. -/
public theorem basin (b : Attracts c x n) : x ∈ interior (Julia.body c) := by
  have t : ∀ᶠ z in 𝓝 x, dist ((quad c)^[n] z) x ≤ dist z x := by
    obtain ⟨μ,h,u⟩ := b.derivative
    have d := h.tendsto_slope.norm.eventually (gt_mem_nhds u)
    filter_upwards [eventually_nhdsWithin_iff.mp d] with z hz
    rcases eq_or_ne z x with e|e
    · simp [e,b.fix]
    specialize hz e
    rw [slope_def_field,norm_div,div_lt_one (norm_sub_pos_iff.mpr e),b.fix] at hz
    simpa [dist_eq_norm] using hz.le
  obtain ⟨B,j⟩ := ((finite_Iio n).image (fun i ↦ ‖(quad c)^[i] x‖)).bddAbove
  have a : ∀ᶠ z in 𝓝 x, ∀ i ∈ Iio n, ‖(quad c)^[i] z‖ < B+1 := by
    rw [eventually_all_finite (finite_Iio n)]
    intro i hi
    have v : Continuous ((quad c)^[i]) := (show Continuous (quad c) by unfold quad; fun_prop).iterate _
    exact v.norm.continuousAt.eventually (gt_mem_nhds
      ((j (mem_image_of_mem (fun i ↦ ‖(quad c)^[i] x‖) hi)).trans_lt (by linarith)))
  obtain ⟨r,p,h⟩ := Metric.eventually_nhds_iff.mp (t.and a)
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds x p) ?_)
  intro z hz
  have y (k : ℕ) : dist (((quad c)^[n])^[k] z) x < r := by
    induction k with
    | zero => exact hz
    | succ k ih => rw [iterate_succ_apply']; exact (h ih).1.trans_lt ih
  apply Tip.bounded_of (B:=B+1) b.mem
  intro i
  have e : (quad c)^[i] = (quad c)^[i%n] ∘ ((quad c)^[n])^[i/n] := by
    rw [← iterate_mul,← iterate_add,Nat.mod_add_div]
  rw [point,e]
  exact ((h (y (i/n))).2 _ (Nat.mod_lt i b.pos)).le
end Hybrid

end
end MandelbrotArea.Periods.Surgery
