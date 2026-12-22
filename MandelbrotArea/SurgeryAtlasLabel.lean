module

public import MandelbrotArea.SurgeryAtlasCurve
public import MandelbrotArea.SurgeryAtlasGradient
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

/-!
# The quartic velocity on every label of the simultaneous atlas
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AtlasMotion
open Real (circleAverage)
open Perturbation Hybrid
open Susceptibility.Phase.Blocks.KernelModulus
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
public lemma mark_time (A : Atlas T) (i : Atlas.Label) :
    AnalyticOnNhd ℂ (fun y ↦ (A.label i.1).mark y i.2.val) (ball 0 1) := by
  intro z v
  have p : (z,i.2.val) ∈ bidisk :=
    in_bidisk.mpr ⟨mem_ball_zero_iff.mp v,mem_ball_zero_iff.mp i.2.property⟩
  exact ((A.label i.1).periodic _ p).comp_of_eq
    (show AnalyticAt ℂ (fun t ↦ (t,i.2.val)) z from analyticAt_id.prod analyticAt_const) rfl

public theorem label_speed (A : Atlas quarticFamily) (i : Atlas.Label) :
    deriv (A.loc i) 0 * 131072 = quarticVelocity (A.loc i 0) := by
  let F := A.loc i
  let G := fun y ↦ (A.label i.1).mark y i.2.val
  let p := period i.1
  have b := mem_ball_zero_iff.mp i.2.property
  have v : ‖(0:ℂ)‖ < 1 := by simp
  obtain ⟨g,u⟩ := A.initial.mark ((A.label i.1).inside v b)
  have a : Attracts (F 0) (G 0) p := ⟨period_pos _,g.1,_,(state _ _ _).2,u⟩
  have x := mem_ball_self (x:=(0:ℂ)) one_pos
  have d : HasDerivAt (fun t : ℂ ↦ 131072*t) (131072:ℂ) 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).const_mul (131072:ℂ)
  have y : HasDerivAt (fun t ↦ F (131072*t)) (deriv F 0 * 131072) 0 :=
    (A.loc_analytic i _ x).differentiableAt.hasDerivAt.comp_of_eq _ d (by simp)
  have z : HasDerivAt (fun t ↦ G (131072*t)) (deriv G 0 * 131072) 0 :=
    (mark_time A i _ x).differentiableAt.hasDerivAt.comp_of_eq _ d (by simp)
  refine curve_speed a g y z (by simp [F]) (by simp [G]) ?_
  filter_upwards [d.continuousAt.eventually
    (isOpen_ball.eventually_mem (show (131072:ℂ)*0 ∈ ball 0 1 by simp))] with t h
  have m := mem_ball_zero_iff.mp h
  exact ⟨((A.label i.1).inside m b).fixed,((A.label i.1).weight m b).trans
    (((A.label i.1).weight v b).symm.trans (A.initial.mult_eq _ _ _))⟩
end AtlasMotion

end
end MandelbrotArea.Periods.Surgery
