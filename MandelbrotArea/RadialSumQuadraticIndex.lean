module

public import MandelbrotArea.RadialSumQuadraticAcceleration
public import MandelbrotArea.PeriodicIndex
public import MandelbrotArea.PowerRegular
public import MandelbrotArea.NeutralBoundary
public import MandelbrotArea.RadialSumLogDiskCycle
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Fixed point index inside an attracting component
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

open Susceptibility Polynomial
variable {v : Turn} {a₀ b₀ : ℂ}

public lemma disjoint_neutral (t : c ∈ attracting) : c ∉ neutral := by
  intro y
  have g := NeutralCycle.boundary y
  rw [← ReturnRatio.frontier_eq,frontier,attracting_open.interior_eq] at g
  exact g.2 t

public lemma simple_inside (t : c ∈ attracting) (h : 0 < n) :
    (periodPoly c n).roots.Nodup := by
  apply nodup_roots
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro z
  simp only [coe_aeval_eq_eval,period_value,period_derivative,ne_eq,sub_eq_zero]
  refine or_iff_not_imp_left.mpr fun d e ↦ ?_
  obtain _|n := n
  · omega
  exact disjoint_neutral t (mem_iUnion.mpr ⟨n,z,(state _ _ _).1.trans
    (not_not.mp d),show ‖mulAt c z (n+1)‖ = 1 by rw [e,norm_one]⟩)

public lemma count_inside (t : c ∈ attracting) (h : 0 < n) :
    (fixed c n).card = 2^n := by
  rw [fixed,Multiset.toFinset_card_of_nodup (simple_inside t h),period_count c h]

public lemma poly_inside (s : c ∈ attracting) (p : 0 < n) :
    periodPoly c n = Lagrange.nodal (fixed c n) id := by
  refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_period c p)).trans ?_
  unfold Lagrange.nodal fixed Finset.prod
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (simple_inside s p)]
  rfl

public theorem index_inside (s : c ∈ attracting) (p : 0 < n) :
    ∑ z ∈ fixed c n, (mulAt c z n-1)⁻¹ = 0 := by
  have q : 1 < (fixed c n).card := by rw [count_inside s p]; exact one_lt_pow₀ (by decide) p.ne'
  have b : degree (1:ℂ[X]) < (fixed c n).card := by
    rw [degree_one]
    exact_mod_cast (show 0 < (fixed c n).card by omega)
  have f := Lagrange.coeff_eq_sum (v:=id) injective_id.injOn b
  rw [Polynomial.coeff_one,ite_eq_right (show (fixed c n).card - 1 ≠ 0 by omega)] at f
  rw [f]
  apply Finset.sum_congr rfl
  intro z m
  rw [← period_derivative,poly_inside s p,Polynomial.eval_one,one_div]
  have t := Lagrange.eval_nodal_derivative_eval_node_eq (v:=id) m
  simp only [id_eq,Lagrange.eval_nodal] at t
  rw [t]
  rfl

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
