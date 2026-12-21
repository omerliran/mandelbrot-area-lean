module

public import MandelbrotArea.FaberDynamicalSet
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
# Area under the critical equipotential and the exterior parameter height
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

open scoped Pointwise

/-- Region bounded by the critical equipotential, including the level itself. -/
@[expose] public def region (c : ℂ) := {z | height c ≤ Julia.value c z}
@[expose] public def size (c : ℂ) := volume.real (region c)/π

public lemma region_one (h : c ∈ M) : region c = Julia.body c := by
  ext z
  rw [region,Set.mem_ofPred_eq,height,critical_height h,body_iff h]
  exact ⟨fun m ↦ le_antisymm (Julia.value_le _ _) m,fun m ↦ m.ge⟩

public lemma height_norm (c : ℂ) : ‖(height c:ℂ)‖ = height c := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (height_pos c)]

public lemma height_ne (c : ℂ) : (height c:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (height_pos c).ne'

public lemma region_scale (c : ℂ) :
    insideSet c (height c) = height c • region c := by
  rw [insideSet_eq (height_ne c) (height_norm c).le,height_norm]
  ext z
  constructor
  · intro d
    exact ⟨z/(height c:ℂ),d,by dsimp only; rw [Complex.real_smul,mul_div_cancel₀ _ (height_ne c)]⟩
  · rintro ⟨w,t,rfl⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [Complex.real_smul,mul_div_cancel_left₀ _ (height_ne c)]
    exact t

public lemma area_region (c : ℂ) :
    area c (height c) = (height c)^2 * size c := by
  rw [area,region_scale,measureReal_def,Measure.addHaar_smul,Complex.finrank_real_complex,
    abs_of_nonneg (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),
    size,measureReal_def,mul_div_assoc]

public lemma parameter_norm (u : z ∈ punctured) :
    (height (param z))^2 = ‖z‖ := by
  have a : ray 2 z = (param z : 𝕊) := by
    rw [ray_eq_pray u.1,RiemannSphere.inv_coe (div_ne_zero (show z ≠ 0 from u.2)
      (pray_ne_zero u.1)),← reciprocal,inv_inv]
  rw [height,multibrot_p,← Super.potential_eqn,f_0,← potential_coe,
    ← norm_bottcher,← a,bottcher_ray u.1]
end Dynamical
end
end MandelbrotArea.Faber
