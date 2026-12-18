module

public import MandelbrotArea.RadialSumLogGapCatalan
public import MandelbrotArea.DiagonalJets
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
# Laurent channels on the period-two disk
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

namespace Gap

open Polynomial

@[expose] public def test (j : ℕ) (z : ℂ) := (pole 0 z)^(j+1+1)

public lemma bulb_coeff (h : period U = 2) (i j : ℕ) :
    coeff (Test.rate (test j) U) i =
      (1/4:ℂ)^(i+1) * ((j+1+i).choose i:ℂ) := by
  have d : Test.rate (test j) U =ᶠ[𝓝 0]
      fun w ↦ 1/4 * (1-1/4*w)⁻¹^(j+1+1) := by
    filter_upwards [Tip.two_at h,(Tip.two_at h).deriv] with w f g
    have y : HasDerivAt (fun z : ℂ ↦ -1+z/4) (1/4) w :=
      ((hasDerivAt_id' w).div_const 4).const_add _
    rw [Test.rate,f,g,y.deriv,test,pole,
      show 0-(-1+w/4) = 1-1/4*w by ring,mul_comm]
  have a : AnalyticAt ℂ (fun z : ℂ ↦ (1-z)⁻¹^(j+1+1)) 0 :=
    ((show AnalyticAt ℂ (fun z : ℂ ↦ 1-z) 0 from analyticAt_const.fun_sub analyticAt_id).fun_inv
      (by norm_num)).fun_pow _
  have l := Diagonal.dilate a (1/4) i
  rw [Reversion.binomial] at l
  rw [coeff_congr d,Reversion.scale (Diagonal.analytic_shift a (1/4)),l,pow_succ']
  ring

public lemma bulb_entry (h : period U = 2) (i j : ℕ) :
    Test.entry (test j) U i =
      (1/4:ℂ)^(i+1) * ((i+1+j).choose j:ℂ) / (j+1:ℂ) := by
  have d := Nat.choose_succ_right_eq (i+1+j) j
  rw [show i+1+j-j = i+1 by omega,
    show i+1+j = j+1+i by omega, Nat.choose_symm_add (a:=j+1) (b:=i)] at d
  have t : ((j+1+i).choose i:ℂ) * (j+1:ℂ) =
      ((i+1+j).choose j:ℂ) * (i+1:ℂ) := by
    rw [show i+1+j=j+1+i by omega]
    exact_mod_cast d
  rw [Test.entry,bulb_coeff h]
  have a : (i+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have b : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [div_eq_div_iff a b,mul_assoc,t,mul_assoc]

public theorem bulb_channel (h : period U = 2) (d : 2 ∣ n) (t : 0 < n) (j : ℕ) :
    Test.channel (test j) n U =
      (2:ℂ)⁻¹^n * ((n/2+j).choose j:ℂ) / (j+1:ℂ) := by
  have a := Nat.div_pos (Nat.le_of_dvd t d) zero_lt_two
  rw [Test.channel,h,bulb_entry h,Nat.sub_add_cancel a,
    show (1/4:ℂ)=((2:ℂ)⁻¹)^2 by norm_num,← pow_mul,Nat.mul_div_cancel' d]

public lemma bulb_block (d : 2 ∣ n) (t : 0 < n) (j : ℕ) :
    ∑ U ∈ Collar.block 2, Test.channel (test j) n U =
      (2:ℂ)⁻¹^n * ((n/2+j).choose j:ℂ) / (j+1:ℂ) := by
  have a := low_counts.2
  rw [TracePair.Arithmetic.count_eq,Fintype.card_coe] at a
  rw [Finset.sum_congr (s₂:=Collar.block 2) (g:=fun _ ↦ (2:ℂ)⁻¹^n *
      ((n/2+j).choose j:ℂ) / (j+1:ℂ)) rfl
    (fun U h ↦ bulb_channel (Collar.mem_block.mp h) d t j),Finset.sum_const,a,one_smul]

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
