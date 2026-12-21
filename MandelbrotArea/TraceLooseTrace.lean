module

public import MandelbrotArea.TraceLooseLive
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The trace gives zero mass locally to every strict trapping region
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open Green Weak

variable {p : P} {μ : Space}

public lemma bump (U : Set P) (m : U ∈ 𝓝 p) :
    ∃ φ : P → ℝ, ContDiff ℝ 2 φ ∧ (∀ y, 0 ≤ φ y) ∧ φ p ≠ 0 ∧ tsupport φ ⊆ U := by
  obtain ⟨R,a,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  let f : ContDiffBump p.1 := ⟨R/2,R,by linarith,by linarith⟩
  let g : ContDiffBump p.2 := ⟨R/2,R,by linarith,by linarith⟩
  refine ⟨fun y ↦ f y.1 * g y.2,
    ((f.contDiff (n:=2)).comp contDiff_fst).mul ((g.contDiff (n:=2)).comp contDiff_snd),
    fun _ ↦ mul_nonneg f.nonneg g.nonneg,?_,?_⟩
  · change f p.1 * g p.2 ≠ 0
    rw [f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le),
      g.one_of_mem_closedBall (mem_closedBall_self g.rIn_pos.le),one_mul]
    exact one_ne_zero
  apply Subset.trans _ b
  apply closure_minimal _ isClosed_closedBall
  intro x h
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  constructor
  · exact le_of_not_gt fun k ↦ h (mul_eq_zero_of_left (f.zero_of_le_dist k.le) _)
  exact le_of_not_gt fun k ↦ h (mul_eq_zero_of_right _ (g.zero_of_le_dist k.le))

public lemma vanish {φ : P → ℝ} (H : Limit μ) (g : ContDiff ℝ 2 φ)
    (b : ∀ y, 0 ≤ φ y) (K : tsupport φ ⊆ box ∩ liveᶜ) :
    (μ : Measure P) (support φ) = 0 := by
  have T := Green.trace H g (K.trans inter_subset_left)
  have J (q : P) : green q.1 q.2 * lap φ q = 0 := by
    by_cases k : q ∈ tsupport φ
    · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
        (f:=uncurry green) (K k).2) _
    have Z (e : P) : second e φ q = 0 :=
      image_eq_zero_of_notMem_tsupport (fun v ↦ k (second_support e φ v))
    simp [lap,pair,Z]
  simp_rw [J,integral_zero] at T
  have W : ∫ q, φ q ∂(μ : Measure P) = 0 := by linarith only [T]
  have I : Integrable φ (μ : Measure P) :=
    g.continuous.integrable_of_hasCompactSupport (Green.compact (K.trans inter_subset_left))
  have A := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall b) I).mp W
  exact ae_iff.mp A

public lemma live_ae (H : Limit μ) : ∀ᵐ p ∂(μ : Measure P), p ∈ interior box → p ∈ live := by
  apply ae_iff.mpr
  apply measure_null_of_locally_null
  intro p h
  change ¬(p ∈ interior box → p ∈ live) at h
  push Not at h
  have W : box ∩ liveᶜ ∈ 𝓝 p :=
    inter_mem (mem_interior_iff_mem_nhds.mp h.1)
      ((isClosed_tsupport _).isOpen_compl.mem_nhds h.2)
  obtain ⟨φ,g,b,v,K⟩ := bump _ W
  exact ⟨support φ,mem_nhdsWithin_of_mem_nhds
    ((isOpen_ne_fun g.continuous continuous_const).mem_nhds v),vanish H g b K⟩

public theorem free_ae (H : Limit μ) :
    ∀ᵐ p ∂(μ : Measure P), p ∈ interior box → Free p.1 p.2 := by
  filter_upwards [live_ae H] with p v using fun h ↦ free (v h)
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
