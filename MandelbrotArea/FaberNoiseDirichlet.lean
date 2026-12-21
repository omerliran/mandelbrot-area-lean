module

public import MandelbrotArea.FaberNoiseMoment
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

public import Ray.Multibrot.PotentialLower
public import Mathlib.Analysis.Complex.JensenFormula

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson

/-!
# The full Dirichlet weight of a critical row is at most four times its degree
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
open Periods (critical critical_entire critical_bound critical_eq)
open Real (log)
open Finset (range)
open Block Layers
open Profile
namespace Noise
open Return
open InnerProductSpace
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Access
open Periods.Renorm.Julia (value_iter)
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

open Periods (attracting attracting_open all_subset)
variable {G H : ℂ → ℝ}

@[expose] public def cost (n j : ℕ) := (j:ℝ)*‖coeff (wave n) j‖^2
@[expose] public def work (n : ℕ) := degree n * power n - Profile.mass (critical n)

public theorem parseval (n : ℕ) :
    HasSum (fun j ↦ ‖coeff (wave n) j‖^2) (power n) := by
  obtain ⟨ρ,_,q,b⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 from one_pos)
  have t : Tendsto ρ atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨b,Eventually.of_forall fun i ↦ (q i).2⟩
  apply abel (d:=0) (ρ:=fun i ↦ (ρ i)^2) (fun _ _ ↦ sq_nonneg _)
    _ _ (fun i ↦ norm_disk (regular n) (q i).1.le (q i).2) ((power_limit n).comp t)
  · exact fun i ↦ ⟨sq_nonneg _,pow_le_one₀ (q i).1.le (q i).2.le⟩
  simpa only [one_pow] using b.pow 2

public theorem cost_sum (n : ℕ) : HasSum (cost n) (work n) := by
  have a := ((chart n).identity).add ((parseval n).mul_left (degree n))
  rw [add_comm (-Profile.mass _),← sub_eq_add_neg] at a
  refine a.congr_fun fun j ↦ ?_
  rw [cost,Profile.work,degree]
  ring

public lemma work_le (n : ℕ) : work n ≤ 4*degree n := by
  have b : 0 ≤ Profile.mass (critical n) :=
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) Real.pi_pos.le
  exact (sub_le_self _ b).trans ((mul_le_mul_of_nonneg_left (power_le n)
    (degree_pos n).le).trans_eq (mul_comm _ _))

public lemma cost_nonneg (n j : ℕ) : 0 ≤ cost n j := by unfold cost;positivity

public lemma radial_gap (p : 0 ≤ s) (q : s ≤ R) (b : R ≤ 1) (j : ℕ) :
    (R^2)^j - (s^2)^j ≤ 2*(R-s)*j := by
  have t : 0 ≤ R^2 - s^2 := sub_nonneg.mpr (pow_le_pow_left₀ p q 2)
  induction j with
  | zero => simp
  | succ j h =>
    rw [pow_succ (R^2) j,pow_succ (s^2) j,Nat.cast_succ]
    have a := mul_le_of_le_one_right t (pow_le_one₀ (n:=j) (sq_nonneg _) (pow_le_one₀ p (q.trans b)))
    have g := mul_le_of_le_one_left (sub_nonneg.mpr
      (pow_le_pow_left₀ (sq_nonneg _) (sub_nonneg.mp t) j)) (pow_le_one₀ (p.trans q) b (n:=2))
    have v := mul_le_mul_of_nonneg_left (show R+s ≤ 2 by linarith) (sub_nonneg.mpr q)
    linarith only [h,a,g,v]
end Noise
end
end MandelbrotArea.Faber
