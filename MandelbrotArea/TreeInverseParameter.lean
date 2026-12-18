module

public import MandelbrotArea.TreeInverseSimple
public import MandelbrotArea.TraceComponents
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Explicit simple residues in the parameter plane
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

public lemma Fills.change (p : AnalyticAt ℂ g 0) (d : deriv g 0 ≠ 0)
    (s : Fills (fun w ↦ w * f (g w)) c) :
    Fills (fun z ↦ z * f (g 0 + z)) (deriv g 0 * c) := by
  have e : ∃ v : ℂ → ℂ, AnalyticAt ℂ v (g 0) ∧ v (g 0) = 0 ∧
      ∀ᶠ z in 𝓝 (g 0), g (v z) = z :=
    ⟨_,p.analyticAt_localInverse d,
      (p.hasStrictDerivAt.eventually_left_inverse d).self_of_nhds,
      p.hasStrictDerivAt.eventually_right_inverse d⟩
  obtain ⟨v,t,m,l⟩ := e
  have u : AnalyticAt ℂ (fun z ↦ g 0 + z) 0 := analyticAt_const.fun_add analyticAt_id
  let h := fun z ↦ v (g 0+z)
  have r : AnalyticAt ℂ h 0 := t.comp_of_eq u (add_zero _)
  have q : h 0 = 0 := by simpa [h]
  have j : ∀ᶠ z in 𝓝 0, g (h z) = g 0 + z := by
    have A := u.continuousAt.tendsto
    rw [add_zero] at A
    exact A.eventually l
  have y : Tendsto h (𝓝[≠] 0) (𝓝[≠] 0) := by
    have at0 := r.continuousAt.tendsto
    rw [q] at at0
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (at0.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [j.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z x k
    intro b
    rw [show h z = 0 from b] at x
    exact k (by simpa using x.symm)
  obtain ⟨J,Z,o,X⟩ := (fills (p.dslope (c:=0))).mul s
  refine ⟨fun z ↦ J (h z),Z.comp_of_eq r q,by simp [q,o,dslope_same],?_⟩
  filter_upwards [y.eventually X,j.filter_mono nhdsWithin_le_nhds] with z x k
  rw [← x]
  have w := sub_smul_dslope g 0 (h z)
  rw [sub_zero,smul_eq_mul,k,add_sub_cancel_left] at w
  rw [k,← mul_assoc,mul_comm _ (h z),w]

/-- Negative of the residue. At the first possible index it is exactly
the derivative of the inverse multiplier. -/
@[expose] public def treeWeight (m : ℕ) (a : ℂ) :=
  (centerDerivative a (duration a-1))⁻¹ *
    cf (m-duration a) (treeKernel a (duration a))

public lemma tree_fills (m : a ∈ candidates i) :
    Fills (fun z ↦ z * treeMass i (a+z)) (-treeWeight i a) := by
  obtain ⟨j,l,v⟩ := candidate_iff.mp m
  let x : ↑centers := ⟨a,j,v⟩
  have r : duration a = index x+1 := cycle x
  have b : duration a ≤ j+1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (isPeriodicPt_iff_minimalPeriod_dvd.mp
      (show IsPeriodicPt (quad a) (j+1) 0 from (zero_start a j).trans v))
  have le : index x+1 ≤ i := by omega
  obtain ⟨k,p⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm] at p
  subst i
  let u := inverseBranch x
  have f := simple_principal u (index_spec x).2 k
  have e : deriv u.g 0 ≠ 0 := right_ne_zero_of_mul_eq_one u.derivative
  have t := Fills.change (f:=treeMass (k+(index x+1))) (u.analytic 0 (mem_ball_self u.pos)) e f
  have h : deriv u.g 0 = (centerDerivative a (index x))⁻¹ :=
    eq_inv_of_mul_eq_one_right u.derivative
  rw [treeWeight,r,Nat.add_sub_cancel,Nat.add_sub_cancel]
  rw [u.center,h,mul_neg] at t
  exact t

end
end MandelbrotArea.Periods.Susceptibility
