module

public import MandelbrotArea.RadialSumCutArcIntegral
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Reducing complex arc flux to the elementary real integral
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace ArcArea

open Real (sin cos arccos arctan)
variable {t l θ : ℝ}

@[expose] public def Jet (g : ℂ → ℂ) (l x y : ℝ) (w : ℂ) :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ g w = c*(x-y*w) ∧
    tangent g w = c*(l*(x-y*w)-y*w)

public lemma square (x y θ : ℝ) :
    ‖(x:ℂ)-y*Endpoint.unit θ‖^2 = scale x y θ := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Endpoint.unit_formula,
    Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,
    Complex.ofReal_im,scale_eq]
  ring

public lemma modulus (e : Jet g l x y (Endpoint.unit θ)) :
    ‖g (Endpoint.unit θ)‖^2 = scale x y θ := by
  obtain ⟨_,d,a,_⟩ := e
  rw [a,norm_mul,d,one_mul,square]

public lemma speed (e : Jet g l x y (Endpoint.unit θ)) :
    (tangent g (Endpoint.unit θ) * conj (g (Endpoint.unit θ))).re =
      flux l x y θ := by
  obtain ⟨c,d,a,b⟩ := e
  have k : c * conj c = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,d];norm_num
  rw [a,b,map_mul,mul_mul_mul_comm,k,one_mul,sub_mul,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,square,Complex.sub_re,←Complex.ofReal_mul,Complex.ofReal_re]
  have v : Endpoint.unit θ * conj (Endpoint.unit θ) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Endpoint.unit_norm];norm_num
  rw [map_sub,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,mul_sub,mul_mul_mul_comm
    (y:ℂ) (Endpoint.unit θ) (y:ℂ),v,mul_one,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofReal_mul,Complex.ofReal_re,
    Endpoint.unit_formula,Complex.exp_ofReal_mul_I_re,flux]
  ring

public theorem density_re (e : Jet g l x y (Endpoint.unit θ)) (h : 0 ≤ r) :
    (density g r (Endpoint.unit θ)).re = π * sample l x y r θ := by
  have b : (min r ‖g (Endpoint.unit θ)‖)^2 = min (r^2) (scale x y θ) := by
    rw [←modulus e]
    rcases le_total r ‖g (Endpoint.unit θ)‖ with l|l
    · rw [min_eq_left l,min_eq_left (pow_le_pow_left₀ h l _)]
    rw [min_eq_right l,min_eq_right (pow_le_pow_left₀ (norm_nonneg _) l _)]
  rw [density,potential,mul_left_comm,mul_assoc,←Complex.ofReal_pow,b,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,sample]
  congr 2
  rw [←speed e,←modulus e,Complex.mul_re,Complex.inv_re,Complex.inv_im,
    Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

public theorem section_eq (t : Inside a) (h : 0 ≤ r) (d : 0 < y) (v : y < x)
    (e : ∀ w : ℂ, ‖w‖ = 1 → Jet (chart U a) l x y w) :
    sectionArea U a r = formula l x y r := by
  let f := fun θ ↦ density (chart U a) r (Endpoint.unit θ)
  have b : Continuous f := (density_cont U t r).comp_continuous
    (continuous_circleMap 0 1) (fun θ ↦ mem_sphere_zero_iff_norm.mpr (Endpoint.unit_norm θ))
  have o : (fun θ ↦ Complex.reCLM (f θ)) = (fun θ ↦ π*sample l x y r θ) := by
    funext θ
    exact density_re (e _ (Endpoint.unit_norm θ)) h
  have eq := congrArg Complex.reCLM (section_mean U t h)
  rw [Real.circleAverage_def,map_smul] at eq
  change (2*π)⁻¹ • Complex.reCLM (∫ θ in (0:ℝ)..(2*π), f θ) =
    Complex.reCLM (sectionArea U a r:ℂ) at eq
  rw [←Complex.reCLM.intervalIntegral_comp_comm
    (b.intervalIntegrable 0 (2*π)),o,intervalIntegral.integral_const_mul,
    integral_full d v,smul_eq_mul,Complex.reCLM_apply,Complex.ofReal_re] at eq
  rw [←eq]
  field_simp

end ArcArea

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
