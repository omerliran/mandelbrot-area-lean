module

public import MandelbrotArea.RadialSumLogPostParametric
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
# A divided difference of the nonfixed periodic trace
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

namespace Post.Potential

open Gap

variable {a : ↑centers}

@[expose] public def divided (z : ℂ) (f : ℂ → ℂ) (c : ℂ) := (f c - f z)/(z-c)

public lemma divided_analytic (d : z ≠ 0) (h : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (divided z f) 0 :=
  (h.fun_sub analyticAt_const).fun_div (analyticAt_const.fun_sub analyticAt_id) (by rwa [sub_zero])

public lemma jet_on (u : a ∈ Susceptibility.roots n) (b : 0 ≠ a.val) (j : ℕ) (d : z ≠ a.val) :
    poleJet n a j z = poleJet n a j 0 - z * poleJet n a (j+1) z := by
  have h := pole_difference u ((pole_analytic b).fun_pow j) b d
  simp only [poleJet,pow_succ,h,neg_mul,sub_eq_add_neg]

public lemma divided_step (u : a ∈ Susceptibility.roots n) (b : 0 ≠ a.val)
    (d : z ≠ 0) (e : z ≠ a.val) (j : ℕ) :
    divided z (poleJet n a j) =ᶠ[𝓝 0]
      fun c ↦ poleJet n a (j+1) z + c * ((-1)*divided z (poleJet n a (j+1)) c) := by
  filter_upwards [eventually_ne_nhds b,eventually_ne_nhds d.symm] with c v w
  rw [divided,jet_on u b j v,jet_on u b j e,divided]
  have t := sub_ne_zero.mpr w.symm
  field_simp
  ring

public theorem divided_coeff (u : a ∈ Susceptibility.roots n) (b : 0 ≠ a.val)
    (d : z ≠ 0) (e : z ≠ a.val) (j q : ℕ) :
    coeff (divided z (poleJet n a j)) q = (-1:ℂ)^q * poleJet n a (j+q+1) z := by
  induction q generalizing j with
  | zero =>
    rw [coeff_congr (divided_step u b d e j),Reversion.zero,Nat.add_zero,zero_mul,add_zero,
      pow_zero,one_mul]
  | succ q ih =>
    have h := divided_analytic d (Gap.jet_analytic u b (j+1))
    have l := (analyticAt_const (v:=(-1:ℂ))).fun_mul h
    have r : AnalyticAt ℂ (fun c ↦ c * (-1*divided z (poleJet n a (j+1)) c)) 0 :=
      analyticAt_id.fun_mul l
    rw [coeff_congr (divided_step u b d e j),coeff_add analyticAt_const r,const_coeff,
      zero_add,Reversion.shift l,Reversion.scale h,ih,pow_succ',
      show j+(q+1) = j+1+q by omega,mul_assoc]

@[expose] public def legal (z : ℂ) := ∀ a : ↑centers, z ≠ a.val

public lemma legal_ne (h : legal z) : z ≠ 0 := h ⟨0,0,rfl⟩

public lemma divided_all (n : ℕ) (z : ℂ) :
    divided z (Gap.combined n) =
      fun c ↦ ∑ p ∈ (n+1).divisors.erase 1, ∑ a ∈ exactCenters p,
        divided z (poleJet n a 0) c := by
  funext c
  simp only [divided,Gap.combined,← Finset.sum_div,← Finset.sum_sub_distrib]

public theorem all_coeff (d : legal z) (n q : ℕ) : coeff (divided z (Gap.combined n)) q =
    (-1:ℂ)^q * ∑ p ∈ (n+1).divisors.erase 1, ∑ a ∈ exactCenters p,
      poleJet n a (q+1) z := by
  have b := legal_ne d
  have a (p : ℕ) (t : p ∈ (n+1).divisors.erase 1) (v : ↑centers) (e : v ∈ exactCenters p) :
      AnalyticAt ℂ (divided z (poleJet n v 0)) 0 :=
    divided_analytic b (Gap.jet_analytic (admissible_index t e).1 (admissible_index t e).2 0)
  rw [divided_all,coeff_fin _ (fun p t ↦ Finset.analyticAt_fun_sum _ (a p t)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun p t ↦ ?_
  rw [coeff_fin _ (a p t),Finset.mul_sum]
  refine Finset.sum_congr rfl fun v e ↦ ?_
  rw [divided_coeff (admissible_index t e).1 (admissible_index t e).2 b (d _),Nat.zero_add]

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
