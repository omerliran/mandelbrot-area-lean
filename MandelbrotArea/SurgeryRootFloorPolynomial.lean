module

public import MandelbrotArea.SurgeryRootFloorCompare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Polynomial comparison at arbitrary cutoffs and a linear estimate at low derivatives
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

public lemma cubic_prices (s : c ∉ attracting) (n : ℕ) :
    Prices c n (fun i ↦ ((i:ℝ)+1)^3) := by
  intro i _ j v
  have q : NoShort c j := fun _ _ m ↦ s (mem_iUnion.mpr ⟨_,m⟩)
  exact (cubic q).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right v 1) 3)
    (norm_nonneg _))

public lemma quartic (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), ((i:ℝ)+1)^3) ≤ ((n:ℝ)+1)^4 := by
  refine le_trans (b:=∑ _i ∈ Finset.range (n+1), ((n:ℝ)+1)^3) ?_ ?_
  · refine Finset.sum_le_sum fun i h ↦ pow_le_pow_left₀ (by positivity) ?_ 3
    exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ (Finset.mem_range.mp h)) 1
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

/-- A polynomial comparison of parameter and dynamical radii, valid
at every cutoff outside the attracting locus. -/
public theorem polynomial_compare :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ n : ℕ,
      ∃ z ∈ zeros c n, dist z c ≤ K*((n:ℝ)+1)^4*proximity c n := by
  obtain ⟨K,t,H⟩ := distance_compare
  refine ⟨K,t,?_⟩
  intro c s n
  obtain ⟨z,e,f⟩ := H s (cubic_prices s n)
  exact ⟨z,e,f.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (quartic n) (zero_le_one.trans t)) (proximity_pos s n).le)⟩

/-- At a low derivative there is also a comparison linear in the
elapsed time after multiplication by the terminal derivative. -/
public theorem low_compare :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {B : ℝ} {n : ℕ},
      c ∉ attracting → Low c B n →
      ∃ z ∈ zeros c n, dist z c * ‖dyn c n‖ ≤ K*B*((n:ℝ)+1)*proximity c n := by
  obtain ⟨K,t,H⟩ := distance_compare
  refine ⟨K,t,?_⟩
  intro c B n s h
  have q : NoShort c n := fun _ _ m ↦ s (mem_iUnion.mpr ⟨_,m⟩)
  have p := norm_pos_iff.mpr q.nonzero
  have u : Prices c n (fun _ ↦ B/‖dyn c n‖) := by
    intro i I j J
    rw [div_mul_eq_mul_div,le_div_iff₀ p,one_mul]
    exact h _ (J.trans I)
  obtain ⟨z,e,f⟩ := H s u
  refine ⟨z,e,(mul_le_mul_of_nonneg_right f p.le).trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp

end
end MandelbrotArea.Periods.Surgery.RootFloor
