module

public import MandelbrotArea.RadialSumForwardBackward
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
# Fixed point evaluation of a single weighted backward sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open Polynomial

public lemma nodal (t : 0 < n) (h : c ∉ forbidden n) :
    periodPoly c n = Lagrange.nodal (fixed c n) id := by
  have b : (periodPoly c n).roots.Nodup := by
    apply nodup_roots
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    simp only [coe_aeval_eq_eval,period_value,period_derivative,ne_eq,sub_eq_zero]
    exact or_iff_not_imp_left.mpr fun d ↦ regular_mul t h ((fixed_iff t).mpr (not_not.mp d))
  refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_period c t)).trans ?_
  unfold Lagrange.nodal fixed Finset.prod
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr b]
  rfl

@[expose] public def interpolant (c : ℂ) (n : ℕ) (z : ℂ) : ℂ[X] :=
  Lagrange.basis (fixed c n) id z

public lemma interpolant_at (t : 0 < n) (h : c ∉ forbidden n)
    (u : z ∈ fixed c n) (d : Periods.point c w n = z) (e : w ≠ z) :
    (mulAt c z n - 1)*(interpolant c n z).eval w + 1 = 0 := by
  have b := sub_ne_zero.mpr (regular_mul t h u)
  have f := sub_ne_zero.mpr e
  rw [interpolant,Lagrange.eval_basis_not_at_node u e,Lagrange.nodalWeight_eq_eval_derivative_nodal u,
    ← nodal t h,period_value,period_derivative,id_eq]
  change (mulAt c z n - 1)*((Periods.point c w n - w) *
    ((mulAt c z n - 1)⁻¹ * (w-z)⁻¹)) + 1 = 0
  rw [d]
  field_simp
  ring

public theorem diagonal_entry (t : 0 < n) (h : c ∉ forbidden n)
    (u : z ∈ fixed c n) (p : ℕ) :
    back c p n (fun w ↦ (interpolant c n z).eval w) z =
      (mulAt c z n^(p+1) - back c p n (fun _ ↦ 1) z)/(mulAt c z n-1) := by
  have d : Periods.point c z n = z := (fixed_iff t).mp u
  have b (w : ℂ) (i : Periods.point c w n = Periods.point c z n) (e : w ≠ z) :=
    interpolant_at t h u (i.trans d) e
  have y := back_single p (nz_mul t h u) b
  have r : (interpolant c n z).eval z = 1 := Lagrange.eval_basis_self (v:=id) injective_id.injOn u
  rw [d,back_add,back_mul,r,
    mul_one,sub_add_cancel] at y
  rw [eq_div_iff (sub_ne_zero.mpr (regular_mul t h u)),pow_succ,mul_comm _ (_-1)]
  exact eq_sub_of_add_eq y

public lemma index_zero (t : 0 < n) (h : c ∉ forbidden n) {P : ℂ[X]}
    (d : P.natDegree < 2^n-1) :
    ∑ z ∈ fixed c n, P.eval z/(mulAt c z n-1) = 0 := by
  have s : P.degree < (fixed c n).card := by
    rw [card_regular t h]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree < 2^n by omega))
  have r := Lagrange.coeff_eq_sum (v:=id) injective_id.injOn s
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [card_regular t h]; exact d)] at r
  rw [r]
  refine Finset.sum_congr rfl fun z u ↦ ?_
  rw [←period_derivative,nodal t h]
  have b := Lagrange.eval_nodal_derivative_eval_node_eq (v:=id) u
  simp only [id_eq,Lagrange.eval_nodal] at b
  rw [b]
  rfl

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
