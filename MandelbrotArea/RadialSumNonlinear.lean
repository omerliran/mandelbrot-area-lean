module

public import MandelbrotArea.RadialSumTransfer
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
/-!
# Cancellation of all terms depending only on affine charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open scoped Classical

/-- Only Taylor orders at least two. -/
@[expose] public def higher (U : ↑components) :=
  ∑' n : ℕ, centerTerm (central U) (n+2)

public lemma higher_sum (U : ↑components) :
    HasSum (fun n ↦ centerTerm (central U) (n+2))
      (volume.real U.val - π * ‖deriv (extended U) 0‖^2) := by
  have e : (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (restrict U hz).symm)
  have s := (hasSum_nat_add_iff' 2).mpr (Collar.area_sum U)
  rw [Finset.sum_range_succ,Finset.sum_range_one] at s
  simpa only [centerTerm,coefficient,Nat.cast_zero,Nat.cast_one,mul_zero,zero_mul,
    zero_add,mul_one,iteratedDeriv_one,e.deriv_eq,Nat.factorial_one,div_one] using s

public lemma polarize (z w : ℂ) :
    ((z-w)*conj (z+w)).re = ‖z‖^2 - ‖w‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.sub_re,
    Complex.add_im,Complex.sub_im,Complex.normSq_apply]
  ring

/-- Nonlinear part at a boundary point. Every term uses either a coefficient
of order at least two or a derivative difference. -/
@[expose] public def nonlinear (U : ↑components) (w : ℂ) :=
  higher U - π * ((deriv (extended U) w - deriv (extended U) 0) *
    conj (deriv (extended U) w + deriv (extended U) 0)).re

public theorem nonlinear_eq (U : ↑components) (w : ℂ) :
    nonlinear U w = volume.real U.val - linearArea U w := by
  rw [nonlinear,higher,(higher_sum U).tsum_eq,polarize,linearArea]
  ring

/-- Transmission of the nonlinear part of the parent chart. The main
cardioid has already been handled exactly by the angle sum. -/
@[expose] public def send (e : Edge) : ℝ :=
  if e.1 = first then 0 else weight e.2 * nonlinear e.1 e.2.val

@[expose] public def correction (U : ↑components) : ℝ :=
  if U = first then 0 else nonlinear U 1 -
    Function.extend target send (fun _ ↦ 0) U

public theorem edge_correction (U : ↑components) (w : Turn) :
    correction (target (U,w)) = volume.real (target (U,w)).val - along (U,w) := by
  have t : target (U,w) ≠ first := fun e ↦ first_not_target ⟨_,e⟩
  rw [correction,ite_eq_right t,distinct.extend_apply,nonlinear_eq,send,along]
  simp only
  by_cases h : U = first
  · rw [ite_eq_left h,ite_eq_left h,sub_zero]
  · rw [ite_eq_right h,ite_eq_right h,nonlinear_eq,transport]
    ring

public theorem correction_eq (U : ↑components) :
    correction U = rest U - inherited U := by
  by_cases u : U = first
  · subst U
    rw [correction,rest,inherited_zero first_not_target]
    simp
  rw [rest,ite_eq_right u]
  by_cases e : U ∈ range target
  · obtain ⟨⟨V,w⟩,rfl⟩ := e
    rw [inherited_edge,edge_correction]
  have v : deriv (extended U) 1 = 0 := not_ne_iff.mp (mt in_range.mpr e)
  rw [inherited_zero e,correction,ite_eq_right u,Function.extend_apply' _ _ _ e,
    nonlinear_eq,linearArea,v]
  simp

public theorem correction_total :
    HasSum correction ((1-factor)*(volume.real attracting - 3*π/8) - π*base) := by
  rw [show (1-factor)*(volume.real attracting - 3*π/8) - π*base =
    (volume.real attracting - 3*π/8) - ((volume.real attracting - 3*π/8)*factor + π*base)
      by ring]
  exact (rest_total.sub inherited_total).congr_fun correction_eq

end Affine

end
end MandelbrotArea.Periods.RadialSum
