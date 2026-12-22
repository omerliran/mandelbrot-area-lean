module

public import MandelbrotArea.SurgeryDeformAnalytic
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

/-!
# Identifying the multiplier with the dynamical derivative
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

variable {a₀ x₀ y₀ u v y₁ z₁ : ℂ} {α₀ β₀ : ℂ → ℂ}
  {D : ℂ × ℂ × ℂ → ℂ × ℂ}
public lemma step_deriv (h : DiffContOnCl ℂ f (ball 0 5))
    (m : quad c x ∈ ball (0:ℂ) 5) (t y : ℂ) :
    HasDerivAt (changeMap c f t y) (2*x+t*(deriv f (quad c x)*(2*x))) x :=
  (quad_deriv y x).fun_add (((h.differentiableOn.differentiableAt (isOpen_ball.mem_nhds m)).hasDerivAt.comp x (quad_deriv c x)).const_mul t)

/-- Near every unperturbed filled point the second entry of the packet
is the actual derivative of the indicated iterate. -/
public lemma packet_weight (h : DiffContOnCl ℂ f (ball 0 5)) (b : x ∈ body c) (n : ℕ) :
    ∀ᶠ p in 𝓝 ((0:ℂ),c,x), HasDerivAt ((changeMap c f p.1 p.2.1)^[n])
      (packet c f p.1 p.2.1 p.2.2 n).2 p.2.2 := by
  induction n with
  | zero => exact Eventually.of_forall (fun p ↦ hasDerivAt_id _)
  | succ n ih =>
    let w := fun p : ℂ × ℂ × ℂ ↦ (packet c f p.1 p.2.1 p.2.2 n).1
    have a : AnalyticAt ℂ w (0,c,x) := analyticAt_fst.comp (analytic_packet c f x h b n)
    have u : ContinuousAt (fun p ↦ quad c (w p)) (0,c,x) :=
      (quad_deriv c _).continuousAt.comp a.continuousAt
    have j : quad c (w (0,c,x)) ∈ ball (0:ℂ) 5 := by
      unfold w
      rw [origin_phase,← point_step,mem_ball_zero_iff]
      exact (b (n+1)).trans_lt (by norm_num)
    filter_upwards [ih,u.eventually (isOpen_ball.eventually_mem j)] with p k m
    have d := step_deriv h m p.1 p.2.1
    rw [packet,iterate_succ']
    dsimp only
    apply d.comp_of_eq _ k
    exact phase_packet ..
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
