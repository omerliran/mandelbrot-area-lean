module

public import MandelbrotArea.RadialSumPairEigen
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
# A rational polynomial for each finite area sum using only holomorphic orbit arithmetic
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

open scoped Classical
open Polynomial
variable {s : Finset (ℕ × ℕ)}

public abbrev Coupling (p : ℕ) := Equiv.Perm (Node p) × Equiv.Perm (Node p)
public abbrev Choices (s : Finset (ℕ × ℕ)) := (i : ↥s) → Coupling i.val.1

@[expose] public def candidate {R : Type} [CommSemiring R]
    (F : ∀ p : ℕ, ℕ → Node p → R) (h : Choices s) :=
  ∑ i : ↥s, (i.val.2:R)*pairing (F i.val.1 i.val.2) (h i)

@[expose] public def equation {R : Type} [CommRing R]
    (F : ∀ p : ℕ, ℕ → Node p → R) (s : Finset (ℕ × ℕ)) : R[X] :=
  ∏ h : Choices s, (X - C (candidate F h))

@[expose] public def chart (p k : ℕ) (u : Node p) := Jet.value (central u.val).val (p-1) k

public lemma chart_eq (p k : ℕ) : chart p k = column (p:=p) k := by
  ext u
  rw [chart,← mark_time u,Jet.value_eq,column]

@[expose] public def equationAt (s : Finset (ℕ × ℕ)) := equation chart s

public theorem equation_monic (s : Finset (ℕ × ℕ)) : (equationAt s).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

@[expose] public def move (σ : Place) (p : ℕ) : Equiv.Perm (Coupling p) :=
  Equiv.prodCongr (Equiv.mulLeft (action σ p)) (Equiv.mulLeft (action σ p))

public lemma move_pairing (σ : Place) (k : ℕ) (h : Coupling p) :
    σ (pairing (value k) h) = pairing (chart p k) (move σ p h) := by
  rw [chart_eq]
  simp only [pairing,map_sum,map_mul,map_value]
  rfl

public theorem equation_map (σ : Place) (s : Finset (ℕ × ℕ)) :
    (equation (fun p k ↦ value (p:=p) k) s).map σ = equationAt s := by
  let e : Equiv.Perm (Choices s) := Equiv.piCongrRight fun i ↦ move σ i.val.1
  rw [equation,Polynomial.map_prod,equationAt,equation]
  refine Fintype.prod_equiv e _ _ fun h ↦ ?_
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  have v : σ (candidate (fun p k ↦ value (p:=p) k) h) = candidate chart (e h) := by
    simp only [candidate,map_sum,map_mul,map_natCast,move_pairing]
    rfl
  rw [v]

public theorem coefficients_rational (s : Finset (ℕ × ℕ)) (j : ℕ) :
    ∃ q : ℚ, (equationAt s).coeff j = q := by
  have d (σ : Place) := congrArg (fun P : ℂ[X] ↦ P.coeff j) (equation_map σ s)
  simp only [coeff_map] at d
  rw [← d basePlace]
  exact rational _ fun σ ↦ (d σ).trans (d _).symm

public theorem candidate_bound (h : Choices s) : ‖candidate chart h‖ ≤ sectionSum s := by
  refine (norm_sum_le _ _).trans ?_
  rw [sectionSum,← Finset.sum_attach s]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul,Complex.norm_natCast,chart_eq,contribution]
  exact mul_le_mul_of_nonneg_left (pairing_le _ _) (Nat.cast_nonneg _)

public theorem choice_peak (s : Finset (ℕ × ℕ)) :
    ∃ h : Choices s, candidate chart h = (sectionSum s : ℂ) := by
  choose u e using extremum
  refine ⟨fun i ↦ u i.val.1,?_⟩
  rw [candidate,sectionSum,← Finset.sum_attach s,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chart_eq,e,contribution,Complex.ofReal_mul,Complex.ofReal_natCast]

public lemma equation_iff (s : Finset (ℕ × ℕ)) (z : ℂ) :
    (equationAt s).eval z = 0 ↔ ∃ h : Choices s, z = candidate chart h := by
  simp only [equationAt,equation,eval_prod,Finset.prod_eq_zero_iff,eval_sub,eval_X,
    eval_C,Finset.mem_univ,true_and,sub_eq_zero]

public theorem root_peak (s : Finset (ℕ × ℕ)) :
    (equationAt s).eval (sectionSum s:ℂ) = 0 ∧
      ∀ z, (equationAt s).eval z = 0 → ‖z‖ ≤ sectionSum s := by
  obtain ⟨h,e⟩ := choice_peak s
  refine ⟨(equation_iff _ _).mpr ⟨h,e.symm⟩,fun z t ↦ ?_⟩
  obtain ⟨v,rfl⟩ := (equation_iff _ _).mp t
  exact candidate_bound v

end TracePair

end
end MandelbrotArea.Periods.RadialSum
