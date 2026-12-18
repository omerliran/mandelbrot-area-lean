module

public import MandelbrotArea.RadialSumLogCommonFilteredSeries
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
# Rational calculation of every exact-period inverse power by polynomial division
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

open Polynomial TracePair.Arithmetic

@[expose] public def divide (p : ℕ) (A : ℕ → ℚ[X]) (k : ℕ) : ℚ[X] :=
  ((A k - ∑ i : Fin k, divide p A i.val * jet p (k-i.val)) *
    recip p (jet p 0)) % exactPoly p
termination_by k

@[expose] public def data (p : ℕ) : ℕ → ℕ → ℚ[X]
  | 0 => fun k ↦ if k = 0 then 1 else 0
  | j+1 => divide p (data p j)

public lemma jet_eq (u : Node p) (n : ℕ) :
    aeval (coordinate u) (jet p n) = coeff (extended u.val) n := by
  rw [jet_eval]
  exact coeff_congr (Tip.near_center u.val) n

public lemma jet_ne (e : 1 < p) (u : Node p) :
    aeval (coordinate u) (jet p 0) ≠ 0 := by
  rw [jet_eq,Reversion.zero]
  exact Post.origin_ne (by rw [Collar.mem_block.mp u.property]; exact e)

public lemma divide_eval (e : 1 < p) (u : Node p) (a : AnalyticAt ℂ f 0)
    {A : ℕ → ℚ[X]} (h : ∀ k, aeval (coordinate u) (A k) = coeff f k) (k : ℕ) :
    aeval (coordinate u) (divide p A k) =
      coeff (fun z ↦ f z / extended u.val z) k := by
  have b := Post.origin_ne (U:=u.val) (by rw [Collar.mem_block.mp u.property]; exact e)
  have v := analyticChart u.val (by simp : ‖(0:ℂ)‖ < 1)
  have d : (fun z ↦ f z / extended u.val z * extended u.val z) =ᶠ[𝓝 0] f := by
    filter_upwards [v.continuousAt.eventually_ne b] with z y
    exact div_mul_cancel₀ _ y
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have l := coeff_congr d k
    rw [coeff_mul (a.fun_div v b) v,Finset.sum_range_succ,Nat.sub_self,Reversion.zero] at l
    rw [divide,eval_mod,map_mul,map_sub,map_sum,h,recip_eval (jet_ne e),jet_eq,Reversion.zero,
      ← div_eq_mul_inv,div_eq_iff b,eq_sub_of_add_eq' l]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul,jet_eq,ih i i.isLt]

public theorem data_eval (e : 1 < p) (u : Node p) (j k : ℕ) :
    aeval (coordinate u) (data p j k) =
      coeff (fun z ↦ (extended u.val z)⁻¹^j) k := by
  induction j generalizing k with
  | zero =>
    simp only [pow_zero,data]
    cases k with
    | zero => simp [Reversion.zero]
    | succ k => simp [const_coeff]
  | succ j ih =>
    have b := Post.origin_ne (U:=u.val) (by rw [Collar.mem_block.mp u.property]; exact e)
    have v := analyticChart u.val (by simp : ‖(0:ℂ)‖ < 1)
    rw [data,divide_eval e u ((v.fun_inv b).fun_pow _) ih]
    simp only [pow_succ,div_eq_mul_inv]

public theorem row_rational (e : 1 < p) (j k : ℕ) :
    row j p k = (TracePair.Arithmetic.residue p (data p (j+1) k):ℂ) := by
  rw [TracePair.Arithmetic.trace,row,← Finset.sum_attach]
  exact Finset.sum_congr rfl fun u _ ↦ (data_eval e u (j+1) k).symm

public theorem filtered_rational (j n m : ℕ) :
    aggregate j n m ∈ Post.Laurent.Q := by
  apply Post.Laurent.Q.sum_mem
  intro p t
  obtain ⟨a,b⟩ := Finset.mem_erase.mp t
  have := divisor_pos b
  exact Post.Laurent.q_iff.mpr ⟨_,(row_rational (by omega : 1 < p) j _).symm⟩

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
