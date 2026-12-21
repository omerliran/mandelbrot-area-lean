module

public import MandelbrotArea.FaberLayersRemainder
public import MandelbrotArea.RadialSumRotationParseval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
/-!
# The regularized exterior expansion of a general polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

/-- An arbitrary exterior Laurent series with finite principal part.
The order d can be any upper bound on the pole order. -/
public structure Expansion (P B : ℂ → ℂ) (d : ℕ) : Prop where
  entire : ∀ z, AnalyticAt ℂ P z
  regular : AnalyticOnNhd ℂ B (ball 0 1)
  relates : ∀ z ∈ punctured, B z = z^d*P (param z)

@[expose] public def velocity (B : ℂ → ℂ) (d : ℕ) (z : ℂ) :=
  z*deriv B z-(d:ℂ)*B z

@[expose] public def work (B : ℂ → ℂ) (d j : ℕ) :=
  ((j:ℝ)-d)*‖coeff B j‖^2

@[expose] public def mass (P : ℂ → ℂ) :=
  (∫ c in MandelbrotArea.M, density P c)/π

public lemma Expansion.euler (h : Expansion P B d) (y : z ∈ punctured) :
    velocity B d z = z^d*(z*deriv (P ∘ param) z) := by
  have e : B =ᶠ[𝓝 z] fun z ↦ z^d*(P ∘ param) z :=
    mem_of_superset ((isOpen_ball.sdiff isClosed_singleton).mem_nhds y) (fun _ b ↦ h.relates _ b)
  have t := ((hasDerivAt_id' z).fun_pow d).fun_mul
    ((h.entire _).comp (param_analytic z y)).differentiableAt.hasDerivAt
  rw [velocity,e.deriv_eq,t.deriv,e.eq_of_nhds]
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
    ring

public lemma Expansion.rim (h : Expansion P B d) (p : 1/2 ≤ R) (q : R < 1)
    (y : z ∈ sphere 0 R) :
    velocity B d z * conj (B z) = ((R:ℂ)^2)^d * (z*chart P P z) := by
  have t := mem_sphere_zero_iff_norm.mp y
  have A : z ∈ punctured :=
    ⟨mem_ball_zero_iff.mpr (t.trans_lt q),norm_pos_iff.mp (by linarith only [t,p])⟩
  have L := exterior_bound A (t.symm ▸ p)
  have W : z^d * conj (z^d) = ((R:ℂ)^2)^d := by
    rw [map_pow,← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,t,Complex.ofReal_pow]
  rw [(chart_off A.2).eq_of_nhds,Faber.pull,
    (cut_local (show ‖param z‖ < 9 by linarith only [L])).eq_of_nhds,
    ← Faber.pull,pull_form (h.entire _) (param_analytic _ A),
    h.euler A,h.relates _ A,map_mul,← W,form,Function.comp_apply]
  ring
end Profile
end
end MandelbrotArea.Faber
