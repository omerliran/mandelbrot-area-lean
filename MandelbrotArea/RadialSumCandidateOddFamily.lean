module

public import MandelbrotArea.RadialSumCandidateOddCosts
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
# Uniqueness in the full family of order filters and integer divisors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Parity

open MandelbrotArea.Periods.RadialSum.Affine

/-- The proposed affine subtraction when all multiples of `d` are removed
and the surviving area weight is divided by `m`. -/
@[expose] public def model (d m : ℕ) :=
  constantPart - fourth/(2*fourth-apery)*(π*excluded d/m)

public theorem model_eq : model 2 105 = oddArea := by
  unfold model oddArea oddTarget
  rw [excluded_two]
  push_cast
  ring

private lemma bounds {x : ℝ} (h : Fits x) :
    0.00109460719 < (2*fourth-apery)/fourth*(constantPart-x) ∧
      (2*fourth-apery)/fourth*(constantPart-x) < 0.00109461680 := by
  have e : 0.00123076214362 ≤ constantPart-x := by linarith [h.2,constant_bounds.1]
  have f : constantPart-x ≤ 0.00123077294363 := by linarith [h.1,constant_bounds.2]
  have u := div_pos Affine.denominator Affine.positive
  constructor
  · refine lt_of_lt_of_le (b:=0.88937346467385188280 * 0.00123076214362) (by norm_num) ?_
    exact mul_le_mul discount.1.le e (by norm_num) u.le
  · refine lt_of_le_of_lt (b:=0.88937346467385188287 * 0.00123077294363) ?_ (by norm_num)
    exact mul_le_mul discount.2.le f (by linarith) (by norm_num)

private lemma forbids (hn : 0 < n) (a : gap k n)
    (l : 0.00109460719 < x) (u : x < 0.00109461680) :
    (m:ℝ)*x*n ≠ π*Affine.factor*n - π*(apery/fourth) := by
  have r : 0 ≤ (n:ℝ) := by positivity
  have h : 0 < x*(n:ℝ) := mul_pos (by linarith) (by positivity)
  have e : (k:ℝ)*109461680*n+348913616427 < 34754351067*n := by exact_mod_cast a.1
  have f : 34754351068*(n:ℝ) < ((k:ℝ)+1)*109460719*n+348913616426 := by exact_mod_cast a.2
  intro j
  rcases le_or_gt m k with b|b
  · have v : (m:ℝ) ≤ k := by exact_mod_cast b
    have z := mul_le_mul_of_nonneg_right v h.le
    have y := mul_le_mul_of_nonneg_left u.le (show 0 ≤ (k:ℝ)*n by positivity)
    have t := mul_le_mul_of_nonneg_right nontrivial_price.1.le r
    linarith only [j,z,y,t,all_price.2,e]
  · have v : (k:ℝ)+1 ≤ m := by exact_mod_cast b
    have z := mul_le_mul_of_nonneg_right v h.le
    have y := mul_le_mul_of_nonneg_left l.le (show 0 ≤ ((k:ℝ)+1)*n by positivity)
    have t := mul_le_mul_of_nonneg_right nontrivial_price.2.le r
    linarith only [j,z,y,t,all_price.1,f]

public theorem unique {m d : ℕ} (hd : 1 < d)
    (l : 0.00109460719 < x) (u : x < 0.00109461680)
    (e : (m:ℝ)*x = π*excluded d) : d = 2 ∧ m = 105 := by
  by_cases p : d = 2
  · rw [p,excluded_two] at e
    refine ⟨p,?_⟩
    have v : 0 < x := by linarith
    have a : (104:ℝ) < m := (lt_of_mul_lt_mul_right
      (by rw [e]; linarith [odd_pi_bounds.1]) v.le)
    have b : (m:ℝ) < 106 := (lt_of_mul_lt_mul_right
      (by rw [e]; linarith [odd_pi_bounds.2]) v.le)
    have i : 104 < m := by exact_mod_cast a
    have j : m < 106 := by exact_mod_cast b
    omega
  obtain ⟨k,v⟩ := gap_all (by omega : 2 < d)
  have t := cost_formula (by omega : 0 < d) le_rfl
  have r : 0 < price d := lt_of_lt_of_le (by positivity : 0 < d^3) t.2
  exfalso
  apply forbids (m:=m) r v l u
  have z : kernelMass d = apery/fourth/(price d:ℝ) := by rw [t.1,mass_one]; rfl
  rw [e,excluded,z]
  field_simp

public theorem fits_iff (hd : 1 < d) (hm : 0 < m) :
    Fits (model d m) ↔ d = 2 ∧ m = 105 := by
  constructor
  · intro h
    have l := bounds h
    apply unique (m:=m) hd l.1 l.2
    have a := Affine.denominator
    have b := Affine.positive
    unfold model
    field_simp
    ring
  · rintro ⟨rfl,rfl⟩
    rw [model_eq]
    exact odd_fits

public theorem model_iff (h : Fits (volume.real attracting)) :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial ↔
      ∃ d m : ℕ, 1 < d ∧ 0 < m ∧
        HasSum Affine.correction (-(π/m)*excluded d) := by
  rw [criterion]
  constructor
  · intro s
    exact ⟨2,105,by decide,by decide,by rw [excluded_two]; push_cast; exact s⟩
  · rintro ⟨d,m,hd,hm,s⟩
    obtain ⟨b,c⟩ := correction_bounds h
    have e : (m:ℝ)*(-(∑' U, Affine.correction U)) = π*excluded d := by
      rw [s.tsum_eq]
      field_simp
    obtain ⟨rfl,rfl⟩ := unique (m:=m) hd b c e
    rw [excluded_two] at s
    push_cast at s
    exact s

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
