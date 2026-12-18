module

public import MandelbrotArea.RadialSumRotationAtom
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

/-!
# Homothetic charts after precomposing by a rotation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

open Product
open scoped Classical

@[expose] public def mixed (p : ℕ) (a b z : ℂ) :=
  mix (fun n ↦ scaled p p p n z) (fun n ↦ scaled p p p n (z/a)) b

public theorem mixed_analytic (p : ℕ) (a b : ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ Product.constant (Fintype.card (Node p × Node p)) (mixed p a b z)) univ := by
  intro z _
  apply table_analytic
  intro n
  unfold mixed mix
  exact Finset.analyticAt_fun_sum _ fun _ _ ↦
    ((analytic _ _ _ _ _).fun_mul (analyticAt_const.fun_mul
      ((analytic _ _ _ _ _).comp (analyticAt_id.div_const (c:=a))))).fun_mul analyticAt_const

public theorem transport (t : 0 < p) (h : ‖a‖ = 1) (b : ℂ) (i j : Node p)
    (e : ∀ z : ℂ, ‖z‖ < 1 → extended i.val z = b*extended j.val (a*z)) :
    a^(2*p)*b^(p*p) = 1 := by
  let R := a^(2*p)*b^(p*p)
  let F := fun z ↦ Product.constant (Fintype.card (Node p × Node p)) (mixed p a R z)
  have y : F = (fun _ ↦ 0) := by
    refine (mixed_analytic p a R).eq_of_eventuallyEq
      (fun _ _ ↦ analyticAt_const) (z₀:=(2:ℂ)) ?_
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < ‖(2:ℂ)‖))] with z l
    have u : 1 < ‖z‖ := l
    have d : 1 ≤ ‖z/a‖ := by rw [norm_div,h,div_one]; exact u.le
    have v := mix_eq (scaled_eq t (le_refl p) u.le) (scaled_eq t (le_refl p) d) R
    refine (constant_iff _ _ v).mpr ⟨(i,j),?_⟩
    dsimp only [R]
    have c : a ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
    rw [e z⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ u),inv_div,div_eq_mul_inv a z,
      mul_pow,div_pow]
    field_simp
    ring
  have d := mix_eq (Product.at_zero t t le_rfl) (Product.at_zero t t le_rfl) R
  have v := congrFun y 0
  simp only [F,mixed,zero_div] at v
  obtain ⟨_,b⟩ := (constant_iff _ _ d).mp v
  have u : top p p p ≠ 0 := by simp [top]
  exact mul_right_cancel₀ u ((sub_eq_zero.mp b).symm.trans (one_mul _).symm)

public theorem rigid (s : period U = period V) (h : ‖a‖ = 1) (d : 0 < r)
    (e : ∀ z : ℂ, ‖z‖ < 1 → extended U z = r*extended V (a*z)) :
    U = V ∧ a = 1 := by
  let i : Node (period V) := ⟨U,Collar.mem_block.mpr s⟩
  let j : Node (period V) := ⟨V,Collar.mem_block.mpr rfl⟩
  have v := congrArg norm (transport (period_pos V) h (r:ℂ) i j e)
  rw [norm_mul,norm_pow,norm_pow,h,one_pow,one_mul,Complex.norm_real,
    Real.norm_of_nonneg d.le,norm_one] at v
  have b := (pow_left_inj₀ d.le zero_le_one (Nat.mul_pos (period_pos V)
    (period_pos V)).ne').mp (v.trans (one_pow _).symm)
  have y := e (1/2) (by norm_num)
  rw [b,Complex.ofReal_one,one_mul] at y
  have w : ‖a*(1/2)‖ < 1 := by rw [norm_mul,h]; norm_num
  obtain ⟨t,l⟩ := Spectrum.univocal (by norm_num) w y
  exact ⟨t,mul_right_cancel₀ (by norm_num : (1:ℂ)/2 ≠ 0) (l.symm.trans (one_mul _).symm)⟩

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
