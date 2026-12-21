module

public import MandelbrotArea.TraceLandingConvergence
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

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod

import Ray.Dynamics.Postcritical
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A jointly Borel choice of dynamical landing points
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
namespace Shore
open Slice (ann open_ann)
open Distortion (annulus polar_integrable)
open MandelbrotArea.Faber.Harmonic (angles radii near_edge)
variable {θ : ℝ}
open Weak
open Green (expression profile curvature slope_at curvature_at smooth)
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {F : ℂ → ℂ} {φ ψ : ℂ → ℝ} {e p : ℂ}

open Julia Parapuzzle Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

open MandelbrotArea.Faber (turn)

@[expose] public def level (n : ℕ) : ℝ := 1-1/((n:ℝ)+1+1)

public theorem between (n : ℕ) : 0 < level n ∧ level n < 1 := by
  unfold level
  rw [sub_pos,div_lt_one (by positivity)]
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact sub_lt_self _ (by positivity)

public theorem to_edge : Tendsto level atTop (𝓝[<] 1) := by
  have A := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have T := A.const_sub 1
  rw [sub_zero] at T
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun n ↦ (between n).2⟩
  unfold level
  simpa only [comp_def,Nat.cast_add,Nat.cast_one] using T

@[expose] public def ray (r : ℝ) : ℂ × ℝ → ℂ :=
  (M ×ˢ (univ : Set ℝ)).piecewise (fun p ↦ approach p.1 p.2 r) (fun _ ↦ 0)

public theorem ray_measurable (a : 0 < r) (b : r < 1) : Measurable (ray r) := by
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const (M_measurable.prod MeasurableSet.univ)
  intro p e
  have v := spoke a b p.2
  have d := external_continuousAt_prod v.1 (c:=p.1) (by rw [critical_height e.1];exact v.2)
  exact (d.comp (f:=fun q : ℂ × ℝ ↦ (q.1,circleMap 0 r q.2))
    (continuous_fst.prodMk ((continuous_circleMap _ _).comp continuous_snd)).continuousAt).continuousWithinAt

@[expose] public def land (c : ℂ) (θ : ℝ) :=
  limUnder atTop (fun n ↦ ray (level n) (c,θ))

public theorem measurable_land : Measurable (uncurry land) := by
  exact (StronglyMeasurable.limUnder (l:=atTop) (f:=fun n ↦ ray (level n))
    (fun n ↦ (ray_measurable (between n).1 (between n).2).stronglyMeasurable)).measurable

public theorem landing (h : c ∈ M) :
    ∀ᵐ θ ∂volume.restrict angles, Tendsto (approach c θ) (𝓝[<] 1) (𝓝 (land c θ)) := by
  filter_upwards [converges h] with θ u
  have E : land c θ = boundaryValue c θ := by
    apply Tendsto.limUnder_eq
    refine (u.comp to_edge).congr' (Eventually.of_forall fun n ↦ ?_)
    simp [ray,Set.piecewise,h]
  rwa [E]
end Shore
end Tube

end
end MandelbrotArea.Periods.Backward
