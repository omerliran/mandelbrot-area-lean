module

public import MandelbrotArea.TraceSum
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A joint test for the unweighted sum and the coverage inequality

The finite sums of residue contributions at one root are also witnesses
for the geometric condition. No continuation of a multiplier map occurs
in the test.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open MeasureTheory

@[expose] public def partialMass (a : ℂ) (m : ℕ) :=
  ∑ k ∈ Finset.range m, mass (duration a*k) a

public lemma prefix_eq (a : ↑centers) (m : ℕ) :
    prefixArea (componentOf a) m = π * partialMass a.val m := by
  have v : central (componentOf a) = a := center_bijection.injective (central_spec _)
  rw [prefixArea,partialMass,Finset.mul_sum,v,cycle]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Jet.term_eq,multiple_mass,centerTerm,mul_assoc]

@[expose] public def condition (c : ℂ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ s : Finset ↑centers, s.card = n ∧
    ∀ a ∈ s, ∃ m, (dist c a.val)^2 ≤ K*n*partialMass a.val m

public theorem coverage_iff (c : ℂ) : Ample c ↔ condition c := by
  classical
  have u := center_bijection.injective
  rw [ample_iff_prefix]
  constructor
  · rintro ⟨K,p,t⟩
    refine ⟨K,p,?_⟩
    filter_upwards [t] with n b
    obtain ⟨s,e,a⟩ := b
    have x : Injective central := fun i j h ↦ by rw [← central_spec i,h,central_spec]
    refine ⟨s.image central,(Finset.card_image_of_injective _ x).trans e,?_⟩
    intro z m
    obtain ⟨U,l,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨k,h⟩ := a U l
    refine ⟨k,le_of_mul_le_mul_right ?_ Real.pi_pos⟩
    have y := prefix_eq (central U) k
    rw [central_spec] at y
    rw [y] at h
    linarith only [h]
  rintro ⟨K,p,t⟩
  refine ⟨K,p,?_⟩
  filter_upwards [t] with n b
  obtain ⟨s,e,a⟩ := b
  refine ⟨s.image componentOf,(Finset.card_image_of_injective _ u).trans e,?_⟩
  intro U m
  obtain ⟨z,l,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨k,h⟩ := a z l
  refine ⟨k,?_⟩
  rw [prefix_eq,show central (componentOf z) = z from u (central_spec _)]
  linarith only [mul_le_mul_of_nonneg_right h Real.pi_pos.le]

public theorem score_identity (c : ℂ) (a : ↑centers) :
    score c (componentOf a) * mass (index a+1) a = (dist c a.val)^2 := by
  have v : central (componentOf a) = a := center_bijection.injective (central_spec _)
  have t := multiple_mass a 1
  rw [Nat.mul_one,coefficient_one,norm_inv] at t
  have b := norm_ne_zero_iff.mpr (centerDerivative_ne (index_spec a).1 (index_spec a).2)
  rw [score,jac,v,t,← show index a = period (componentOf a)-1 from rfl]
  push_cast
  field_simp

end
end MandelbrotArea.Periods.Susceptibility
