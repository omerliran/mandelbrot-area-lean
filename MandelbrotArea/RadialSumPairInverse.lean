module

public import MandelbrotArea.RadialSumPairTrace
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
# The extended Euclidean algorithm for both jet denominators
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

/-- Invert a denominator simultaneously at every center of this period. -/
@[expose] public def recip (p : ℕ) (A : ℚ[X]) : ℚ[X] :=
  let Q := exactPoly p
  (C ((EuclideanDomain.gcd A Q).coeff 0)⁻¹ * EuclideanDomain.gcdA A Q) % Q

public theorem recip_eval {A : ℚ[X]} (h : ∀ u : Node p, aeval (coordinate u) A ≠ 0)
    (u : Node p) : aeval (coordinate u) (recip p A) = (aeval (coordinate u) A)⁻¹ := by
  have cop : IsCoprime A (exactPoly p) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
    intro a
    by_cases e : aeval a (exactPoly p) = 0
    · obtain ⟨v,rfl⟩ := (members p a).mp e
      exact Or.inl (h v)
    exact Or.inr e
  let G := EuclideanDomain.gcd A (exactPoly p)
  have one : IsUnit G :=
    cop.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have d := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit one)
  have nz := (one.map (aeval (coordinate u))).ne_zero
  have e : aeval (coordinate u) G =
      aeval (coordinate u) A * aeval (coordinate u) (EuclideanDomain.gcdA A (exactPoly p)) := by
    rw [show G = _ from EuclideanDomain.gcd_eq_gcd_ab A (exactPoly p),map_add,map_mul,
      map_mul,vanish,zero_mul,add_zero]
  simp only [recip,eval_mod,map_mul,aeval_C,map_inv₀]
  rw [← aeval_C,← d]
  have t := h u
  field_simp
  rw [mul_comm,e]

@[expose] public def velocity : ℕ → ℚ[X]
  | 0 => 1
  | n+1 => 2*orbitPoly n*velocity n+1

public lemma velocity_eval (a : ℂ) (n : ℕ) :
    aeval a (velocity n) = Jet.sensitivity a n := by
  induction n with
  | zero => simp [velocity,Jet.sensitivity]
  | succ n ih =>
    rw [velocity,map_add,map_mul,map_mul,map_ofNat,orbit_eval,ih,map_one,Jet.sensitivity]

public theorem speed_inv (u : Node p) :
    aeval (coordinate u) (recip p (velocity (p-1))) = (Jet.sensitivity (coordinate u) (p-1))⁻¹ := by
  rw [recip_eval,velocity_eval]
  intro v
  rw [velocity_eval,Jet.sensitivity_eq,← mark_time v]
  exact center_simple (index_spec (central v.val)).1

public theorem tangent_inv (u : Node p) :
    aeval (coordinate u) (recip p (2*slope (p-1))) = (2*dyn (coordinate u) (p-1))⁻¹ := by
  rw [recip_eval,map_mul,map_ofNat,slope_eval]
  intro v
  rw [map_mul,map_ofNat,slope_eval,← mark_time v]
  exact mul_ne_zero two_ne_zero (dyn_before_return (index_spec (central v.val)).2)

end Arithmetic

end TracePair

end
end MandelbrotArea.Periods.RadialSum
