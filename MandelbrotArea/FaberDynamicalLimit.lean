module

public import MandelbrotArea.FaberDynamicalAverage
public import MandelbrotArea.FaberDynamicalParseval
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
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The radial limit of the mean critical area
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
open Profile
namespace Dynamical

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

public lemma damp_bound (p : 0 ≤ R) (q : R ≤ 1) (x : ℕ × ℕ) :
    ‖damp R x‖ ≤ weights x := by
  rw [damp,Real.norm_of_nonneg (mul_nonneg (Layers.nonneg x)
    (pow_nonneg (sq_nonneg _) _))]
  exact mul_le_of_le_one_right (Layers.nonneg _) (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ p q))

public theorem mean_formula (p : 0 < R) (q : R < 1) :
    circleAverage deficit 0 R = 1 - ∑' x, damp R x := by
  have h : Summable (damp R) := Summable.of_norm_bounded summable_weights (damp_bound p.le q.le)
  have u : circleAverage deficit 0 R =
      circleAverage (fun z ↦ 1 - captured z) 0 R := by
    apply Real.circleAverage_congr_sphere
    rw [abs_of_pos p]
    intro z a
    dsimp only
    rw [capture_eq (on_sphere p q a),sub_sub_cancel]
  rw [u,Real.circleAverage_fun_sub (circleIntegrable_const ..) (capture_integrable p q),
    Real.circleAverage_const,← (mean_sum p q).tsum_eq,h.tsum_prod]
  congr 1
  exact tsum_congr fun m ↦ (term_mean p.le q m).tsum_eq.symm

public lemma radii : ∀ᶠ R : ℝ in 𝓝[<] 1, 0 < R ∧ R < 1 :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
    self_mem_nhdsWithin

public lemma damp_limit : Tendsto (fun R ↦ ∑' x, damp R x) (𝓝[<] 1) (𝓝 total) := by
  refine tendsto_tsum_of_dominated_convergence (f:=damp) summable_weights (fun x ↦ ?_)
    (radii.mono fun R u ↦ damp_bound u.1.le u.2.le)
  have t : Tendsto (fun R : ℝ ↦ R) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  simpa only [damp,one_pow,mul_one] using ((t.pow 2).pow x.2).const_mul (weights x)

public theorem deficit_limit :
    Tendsto (fun R ↦ circleAverage deficit 0 R) (𝓝[<] 1) (𝓝 (1-total)) :=
  (tendsto_const_nhds.sub damp_limit).congr' (radii.mono fun _ u ↦
    (mean_formula u.1 u.2).symm)

public theorem area_limit :
    Tendsto (fun R ↦ circleAverage (fun z ↦ size (param z)) 0 R) (𝓝[<] 1) (𝓝 (1-total)) := by
  have t : Tendsto (fun R : ℝ ↦ R) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have h := deficit_limit.div t one_ne_zero
  rw [div_one] at h
  refine h.congr' (radii.mono fun R u ↦ ?_)
  have e : circleAverage deficit 0 R =
      circleAverage (fun z ↦ R • size (param z)) 0 R := by
    apply Real.circleAverage_congr_sphere
    rw [abs_of_pos u.1]
    exact fun z b ↦ by dsimp only; rw [deficit,mem_sphere_zero_iff_norm.mp b,smul_eq_mul]
  dsimp only [Pi.div_apply]
  rw [e,Real.circleAverage_fun_smul,smul_eq_mul,mul_div_cancel_left₀ _ u.1.ne']

public theorem saturation_iff : total = 1 ↔
    Tendsto (fun R ↦ circleAverage (fun z ↦ size (param z)) 0 R) (𝓝[<] 1) (𝓝 0) := by
  constructor
  · intro e
    simpa only [e,sub_self] using area_limit
  · exact fun h ↦ (sub_eq_zero.mp (tendsto_nhds_unique area_limit h)).symm
end Dynamical
end
end MandelbrotArea.Faber
