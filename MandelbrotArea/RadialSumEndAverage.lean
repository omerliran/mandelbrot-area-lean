module

public import MandelbrotArea.RadialSumEndControl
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
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Continuity of the boundary average at radius one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Endpoint

open Susceptibility Rotation
open Real (circleAverage)
open Complex (I)
variable {u v : ℂ} {r s : ℕ}

@[expose] public def unit := circleMap 0 1

public lemma unit_norm (θ : ℝ) : ‖unit θ‖ = 1 := by
  rw [unit,norm_circleMap_zero,abs_one]

public lemma unit_ne (θ : ℝ) : unit θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [unit_norm];norm_num)

public lemma unit_formula (θ : ℝ) : unit θ = Complex.exp (θ*I) := by
  rw [unit,circleMap_zero,Complex.ofReal_one,one_mul]

public lemma unit_zero : unit 0 = 1 := by simp [unit_formula]

public lemma unit_one : unit (2*π) = 1 := by
  rw [unit_formula,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]

public lemma unit_regular {θ : ℝ} (e : θ ∈ Ioo 0 (2*π)) : unit θ ≠ 1 := by
  intro h
  have y : Set.InjOn unit (Ico 0 (2*π)) :=
    injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)
  exact e.1.ne (y ⟨le_rfl,by positivity⟩ ⟨e.1.le,e.2⟩ (unit_zero.trans h.symm))

public lemma scaled_norm (b : 1/2 ≤ x) (θ : ℝ) : ‖(x:ℂ)*unit θ‖ = x := by
  rw [norm_mul,unit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ x)]

public lemma continuous_scaled (q : ℕ) (b : 1/2 ≤ x) (h : x ≤ 1)
    {θ : ℝ} (e : θ ∈ Ioo 0 (2*π)) : ContinuousAt (G q) (x * unit θ) := by
  have y := scaled_norm b θ
  refine continuous_G (y.le.trans h) ?_ (norm_ne_zero_iff.mp (by linarith)) q
  intro l
  rw [l,norm_one] at y
  subst x
  rw [Complex.ofReal_one,one_mul] at l
  exact unit_regular e l

public lemma continuous_angle (q : ℕ) (b : 1/2 ≤ x) (h : x ≤ 1) :
    ContinuousOn (fun θ ↦ G q (x * unit θ)) (Ioo 0 (2*π)) := fun _ e ↦
  ((continuous_scaled q b h e).comp (f:=fun θ ↦ (x:ℂ)*unit θ) (continuousAt_const.mul
    (continuous_circleMap 0 1).continuousAt)).continuousWithinAt

public lemma circle_bound (q : ℕ) (b : 1/2 ≤ x) (h : x ≤ 1) (θ : ℝ) :
    ‖G q (x * unit θ)‖ ≤ cap q := by
  apply bounded <;> rw [scaled_norm b] <;> assumption

public lemma measurable (q : ℕ) (b : 1/2 ≤ x) (h : x ≤ 1) :
    AEStronglyMeasurable (fun θ ↦ G q (x * unit θ))
      (volume.restrict (uIoc 0 (2*π))) := by
  rw [uIoc_of_le (by positivity : (0:ℝ) ≤ 2*π),←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (continuous_angle q b h).aestronglyMeasurable measurableSet_Ioo

public lemma integrable (q : ℕ) : IntervalIntegrable (fun θ ↦ G q (unit θ)) volume 0 (2*π) := by
  have y := measurable (x:=1) q (by norm_num) le_rfl
  simp only [Complex.ofReal_one,one_mul] at y
  refine (intervalIntegrable_const (c:=cap q)).mono_fun' y (ae_of_all _ fun θ ↦ ?_)
  simpa only [Complex.ofReal_one,one_mul] using circle_bound (x:=1) q (by norm_num) le_rfl θ

public lemma near_one : ∀ᶠ x in 𝓝[<] (1:ℝ), 1/2 ≤ x ∧ x < 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with x h b
  exact ⟨le_of_lt b,h⟩

public theorem average_limit (q : ℕ) : Tendsto (average q) (𝓝[<] (1:ℝ)) (𝓝 (average q 1)) := by
  have y : Tendsto (fun x : ℝ ↦ ∫ θ in (0:ℝ)..2*π, G q (x * unit θ)) (𝓝[<] 1)
      (𝓝 (∫ θ in (0:ℝ)..2*π, G q ((1:ℝ) * unit θ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ:=volume) (a:=0) (b:=2*π) (F:=fun (x : ℝ) θ ↦ G q (x * unit θ)) (fun _ ↦ cap q) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [near_one] with x e
      exact measurable q e.1 e.2.le
    · filter_upwards [near_one] with x e
      exact ae_of_all _ fun θ _ ↦ circle_bound q e.1 e.2.le θ
    · rw [←ae_restrict_iff' measurableSet_uIoc,
        uIoc_of_le (by positivity : (0:ℝ) ≤ 2*π),←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun θ e ↦ ?_
      have a : ContinuousAt (fun x : ℝ ↦ (x:ℂ)*unit θ) 1 := by fun_prop
      exact ((continuous_scaled q (by norm_num : (1:ℝ)/2 ≤ 1) le_rfl e).comp (f:=fun x : ℝ ↦ (x:ℂ)*unit θ) a).tendsto.mono_left
        nhdsWithin_le_nhds
  exact y.const_smul _

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
