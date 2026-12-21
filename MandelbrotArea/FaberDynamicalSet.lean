module

public import MandelbrotArea.FaberDynamicalEnergy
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

/-!
# The omitted region at every height and its filled Julia specialization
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

public theorem insideSet_eq (v : a ≠ 0) (h : ‖a‖ ≤ height c) :
    insideSet c a = {z | ‖a‖ ≤ Julia.value c (z/a)} := by
  ext z
  change (z ∉ curve c a '' norm_Ioi 1) ↔ ‖a‖ ≤ Julia.value c (z/a)
  constructor
  · intro d
    by_contra! g
    have m : (c,((z/a:ℂ):𝕊)) ∈ (superF 2).post := g.trans_le h
    let w := Julia.coord c (z/a)
    have l : ‖w‖ = Julia.value c (z/a) := Julia.coord_norm _ _
    have b : 0 < ‖w‖ := l.symm ▸ Julia.value_pos _ _
    have y := norm_pos_iff.mp b
    have E : external c w = z/a := by
      rw [external,show w = Julia.coord c (z/a) from rfl,Julia.coord,
        Super.ray_bottcher _ m,toComplex_coe]
    apply d
    refine ⟨a/w,?_,?_⟩
    · change 1 < ‖a/w‖
      rw [norm_div,lt_div_iff₀ b,one_mul,l]
      exact g
    rw [curve_eq v (div_ne_zero v y),show a*(a/w)⁻¹ = w by field_simp,E]
    field_simp
  · rintro d ⟨w,p,rfl⟩
    change 1 < ‖w‖ at p
    have x := norm_pos_iff.mp (one_pos.trans p)
    have t : ‖a*w⁻¹‖ < ‖a‖ := by
      rw [norm_mul,norm_inv]
      exact mul_lt_of_lt_one_right (norm_pos_iff.mpr v) (inv_lt_one_of_one_lt₀ p)
    rw [curve_eq v x,mul_div_cancel_left₀ _ v,external_value_of_ext
      (norm_pos_iff.mpr (mul_ne_zero v (inv_ne_zero x))) (t.trans_le h)] at d
    exact t.not_ge d

public lemma at_one (h : c ∈ M) : insideSet c 1 = Julia.body c := by
  rw [insideSet_eq one_ne_zero (by rw [height,critical_height h,norm_one])]
  ext z
  rw [body_iff h,Set.mem_ofPred_eq,div_one,norm_one]
  exact ⟨fun m ↦ le_antisymm (Julia.value_le _ _) m,fun m ↦ m.ge⟩

public theorem julia_series (h : c ∈ M) :
    HasSum (fun m : ℕ ↦ (2*(m:ℝ)+1)*‖polynomial (m+1) c‖^2)
      (1-volume.real (Julia.body c)/π) := by
  have u := series one_ne_zero (c:=c) (by rw [height,critical_height h,norm_one])
  rw [area,at_one h] at u
  exact u.congr_fun fun m ↦ by simp only [weight,one_pow,one_mul]
end Dynamical
end
end MandelbrotArea.Faber
