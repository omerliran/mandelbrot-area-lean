module

public import MandelbrotArea.RadialSumPairRational
public import MandelbrotArea.CenterProducts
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
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The period polynomial for the rational pairing moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Arithmetic

open Polynomial

/-- Monic critical relation over the rationals. -/
@[expose] public def orbitPoly (n : ℕ) : ℚ[X] := (gleason n).map (algebraMap ℤ ℚ)

/-- Derivative in the dynamical variable evaluated along the critical orbit. -/
@[expose] public def slope : ℕ → ℚ[X]
  | 0 => 1
  | n+1 => 2*orbitPoly n*slope n

public lemma orbit_monic (n : ℕ) : (orbitPoly n).Monic := (gleason_monic n).1.map _

public lemma orbit_eval (a : ℂ) (n : ℕ) : aeval a (orbitPoly n) = critical n a := by
  rw [orbitPoly,aeval_map_algebraMap,gleason_eval]

public lemma slope_eval (a : ℂ) (n : ℕ) : aeval a (slope n) = dyn a n := by
  induction n with
  | zero => simp [slope,dyn,orbit]
  | succ n ih => rw [slope,map_mul,map_mul,map_ofNat,orbit_eval,ih,dyn_succ]

public theorem no_return (a : ℂ) (n : ℕ) :
    aeval a (slope n) ≠ 0 ↔ ∀ i < n, critical i a ≠ 0 := by
  rw [slope_eval]
  refine ⟨?_,dyn_before_return⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dyn_succ]
    intro h i l
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with t|rfl
    · exact ih (right_ne_zero_of_mul h) i t
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)

/-- Remove lower periods in a single gcd. -/
@[expose] public def lower (n : ℕ) : ℚ[X] :=
  normalize (EuclideanDomain.gcd (orbitPoly n) (slope n))

public lemma lower_dvd (n : ℕ) : lower n ∣ orbitPoly n :=
  normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)

public lemma lower_monic (n : ℕ) : (lower n).Monic :=
  monic_normalize (ne_zero_of_dvd_ne_zero (orbit_monic n).ne_zero
    (EuclideanDomain.gcd_dvd_left _ _))

@[expose] public def exactPoly : ℕ → ℚ[X]
  | 0 => 1
  | n+1 => orbitPoly n / lower n

public lemma factor (n : ℕ) : lower n * exactPoly (n+1) = orbitPoly n := by
  rw [exactPoly,EuclideanDomain.mul_div_cancel' (lower_monic n).ne_zero (lower_dvd n)]

public theorem monic (p : ℕ) : (exactPoly p).Monic := by
  cases p with
  | zero => rw [exactPoly]; exact monic_one
  | succ n =>
    apply (lower_monic n).of_mul_monic_left
    rw [factor]
    exact orbit_monic n

public lemma zero_of_dvd {A B : ℚ[X]} (h : A ∣ B) (e : aeval a A = 0) : aeval a B = 0 := by
  obtain ⟨t,rfl⟩ := h
  rw [map_mul,e,zero_mul]

public theorem lower_eval (a : ℂ) (n : ℕ) :
    aeval a (lower n) = 0 ↔ critical n a = 0 ∧ dyn a n = 0 := by
  rw [← orbit_eval,← slope_eval]
  refine ⟨fun h ↦ ⟨zero_of_dvd (lower_dvd _) h,
    zero_of_dvd (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)) h⟩,?_⟩
  rintro ⟨e,d⟩
  apply zero_of_dvd (dvd_normalize_iff.mpr (dvd_refl _))
  rw [EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,e,d,zero_mul,zero_mul,zero_add]

public abbrev complexPoly (A : ℚ[X]) : ℂ[X] := A.map (algebraMap ℚ ℂ)

public lemma mem_roots_iff {A : ℚ[X]} (h : A.Monic) :
    a ∈ (complexPoly A).roots ↔ aeval a A = 0 := by
  rw [mem_roots (h.map _).ne_zero,IsRoot,eval_map,aeval_def]

public lemma disjoint (n : ℕ) :
    (complexPoly (exactPoly (n+1))).roots.Nodup ∧
    Disjoint (complexPoly (lower n)).roots (complexPoly (exactPoly (n+1))).roots := by
  have h := CenterCount.nodup (Nat.zero_le n)
  have e : CenterCount.poly n 0 =
      complexPoly (lower n) * complexPoly (exactPoly (n+1)) := by
    rw [CenterCount.poly,complexPoly,← Polynomial.map_mul,factor,orbitPoly,
      Polynomial.map_map,← IsScalarTower.algebraMap_eq]
  rw [e,roots_mul (mul_ne_zero ((lower_monic n).map _).ne_zero
    ((monic _).map _).ne_zero),Multiset.nodup_add] at h
  exact h.2

public theorem simple (p : ℕ) : (complexPoly (exactPoly p)).roots.Nodup := by
  cases p with
  | zero => simp [complexPoly,exactPoly]
  | succ n => exact (disjoint n).1

public theorem primitive_iff (n : ℕ) (a : ℂ) :
    aeval a (exactPoly (n+1)) = 0 ↔
      critical n a = 0 ∧ ∀ i < n, critical i a ≠ 0 := by
  rw [← no_return,slope_eval]
  constructor
  · intro t
    have v : critical n a = 0 := by rw [← orbit_eval,← factor,map_mul,t,mul_zero]
    refine ⟨v,fun d ↦ ?_⟩
    exact Multiset.disjoint_left.mp (disjoint n).2
      ((mem_roots_iff (lower_monic n)).mpr ((lower_eval _ _).mpr ⟨v,d⟩))
      ((mem_roots_iff (monic _)).mpr t)
  rintro ⟨v,d⟩
  have y := (orbit_eval a n).trans v
  rw [← factor,map_mul] at y
  exact (mul_eq_zero.mp y).resolve_left (fun w ↦ d ((lower_eval _ _).mp w).2)

end Arithmetic

end TracePair

end
end MandelbrotArea.Periods.RadialSum
