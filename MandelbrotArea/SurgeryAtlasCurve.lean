module

public import MandelbrotArea.SurgeryAtlasLaw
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
# Velocity of any differentiable quartic continuation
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
/-- Identify the velocity of any differentiable quartic continuation by
the same marked inverse system, independently of the chosen chart. -/
public theorem curve_speed (a : Attracts c x q) (l : ExactMark c x q)
    (d : HasDerivAt f u 0) (r : HasDerivAt g v 0) (p : f 0 = c) (b : g 0 = x)
    (k : ∀ᶠ y in 𝓝 (0:ℂ),
      (act (quarticFamily (131072*y)) (f y))^[q] (g y) = g y ∧
      mult (quarticFamily (131072*y)) q (f y) (g y) = mulAt c x q) :
    u = quarticVelocity c := by
  cases q with
  | zero => exact (lt_irrefl 0 a.pos).elim
  | succ n =>
    let F := fun z : ℂ ↦ (z-c)^2
    have h : DiffContOnCl ℂ F (ball 0 5) :=
      (show Differentiable ℂ F by unfold F; fun_prop).diffContOnCl
    have m := interior_subset (Hybrid.basin a)
    have t : Tendsto (fun y ↦ (y,f y,g y)) (𝓝 0) (𝓝 ((0:ℂ),c,x)) := by
      rw [← p,← b]
      exact tendsto_id.prodMk_nhds (d.continuousAt.prodMk_nhds r.continuousAt)
    have s : ∀ᶠ y in 𝓝 (0:ℂ), packet c F y (f y) (g y) (n+1) = (g y,mulAt c x (n+1)) := by
      filter_upwards [k,t.eventually (packet_weight h m (n+1))] with y e j
      rw [mult,explicit_map c] at e
      refine Prod.ext ((phase_packet ..).trans e.1) (j.deriv.symm.trans e.2)
    obtain ⟨i,j⟩ := trajectory h m p b d r (n+1)
    apply (show driven c x F u v (n+1) = (v,0) → u = quarticVelocity c from
      fun e ↦ ((velocity a l h _ _).mp e).1)
    apply Prod.ext
    · exact (i.congr_of_eventuallyEq (show g =ᶠ[𝓝 (0:ℂ)]
        fun y ↦ (packet c F y (f y) (g y) (n+1)).1 from
        s.mono fun _ e ↦ (congrArg Prod.fst e).symm)).unique r
    exact (j.congr_of_eventuallyEq (show (fun _ ↦ mulAt c x (n+1)) =ᶠ[𝓝 (0:ℂ)]
      fun y ↦ (packet c F y (f y) (g y) (n+1)).2 from
      s.mono fun _ e ↦ by simp only [e])).unique (hasDerivAt_const _ _)
end AtlasMotion

end
end MandelbrotArea.Periods.Surgery
