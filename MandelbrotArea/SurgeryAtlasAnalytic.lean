module

public import MandelbrotArea.SurgeryAtlasBase
public import MandelbrotArea.PerturbMixed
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
# Analytic parameter motion in time and space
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
public theorem analytic (A : Atlas T) (p : ‖e‖ < 1) (m : c ∈ attracting) :
    AnalyticAt ℂ (uncurry (move A)) (e,c) := by
  rw [← components_cover] at m
  obtain ⟨V,y⟩ := mem_iUnion.mp m
  have d : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (z.1,Hybrid.coord V z.2)) (e,c) :=
    analyticAt_fst.prod ((coord_an V c y).comp_of_eq analyticAt_snd rfl)
  have t := (A.label V).analytic (e,Hybrid.coord V c) (in_bidisk.mpr
    ⟨p,mem_ball_zero_iff.mp (coord_mem y).1⟩)
  apply (t.comp_of_eq d rfl).congr
  filter_upwards [continuous_snd.continuousAt.eventually
    ((component_open V.property).eventually_mem y)] with z b
  exact (on_component A _ b).symm

public theorem slice (A : Atlas T) (p : ‖e‖ < 1) :
    AnalyticOnNhd ℂ (move A e) attracting := by
  intro c m
  exact (analytic A p m).comp_of_eq (show AnalyticAt ℂ (fun z ↦ (e,z)) c from
    analyticAt_const.prod analyticAt_id) rfl

public theorem time (A : Atlas T) (m : c ∈ attracting) :
    AnalyticOnNhd ℂ (fun e ↦ move A e c) (ball 0 1) := by
  intro e p
  exact (analytic A (mem_ball_zero_iff.mp p) m).comp_of_eq (show
    AnalyticAt ℂ (fun z ↦ (z,c)) e from analyticAt_id.prod analyticAt_const) rfl

@[expose] public def speed (A : Atlas T) (c : ℂ) := deriv (fun e ↦ move A e c) 0

public lemma speed_eq (A : Atlas T) (m : c ∈ attracting) :
    speed A c = changeAt (uncurry (move A)) 0 c := by
  have d := (analytic A (by norm_num : ‖(0:ℂ)‖ < 1) m).differentiableAt.hasFDerivAt
  exact (d.comp_hasDerivAt_of_eq (0:ℂ) ((hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) c)) rfl).deriv

public theorem speed_analytic (A : Atlas T) : AnalyticOnNhd ℂ (speed A) attracting := by
  intro c m
  apply (change_analytic (analytic A (by norm_num : ‖(0:ℂ)‖ < 1) m)).congr
  exact (attracting_open.eventually_mem m).mono fun _ b ↦ (speed_eq A b).symm
end AtlasMotion

end
end MandelbrotArea.Periods.Surgery
