module

public import MandelbrotArea.RadialSumResidue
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

/-!
# Independent accumulation in the shifted parameter statistics
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

/-- Value selected by the divisibility pattern of a positive integer. -/
@[expose] public def value (p : ℕ) := (2 * Real.log 16 / π) * volume.real (test p)

public lemma value_pos (h : 0 < p) : 0 < value p :=
  lt_of_lt_of_le (by norm_num) (base h)

public theorem value_lt (h : 0 < p) (v : 1 < q) : value p < value (p*q) := by
  have u := Nat.mul_pos h (Nat.zero_lt_of_lt v)
  have y : p < p*q := lt_mul_of_one_lt_right h v
  have s : test p ∪ layer (p*q) ⊆ test (p*q) := by
    rintro c (e | e)
    · obtain ⟨z,t⟩ := mem_test.mp e
      exact mem_test.mpr ⟨z,(lift t u (dvd_mul_right _ _)).1⟩
    · exact (mem_layer.mp e).1
  have d : Disjoint (test p) (layer (p*q)) :=
    disjoint_left.mpr fun _ a b ↦ (mem_layer.mp b).2 p y a
  have n := measure_ne_top_of_subset (test_subset (p*q)) Interior.finite_M
  have t := measureReal_mono s n
  rw [measureReal_union d (layer_measurable _)
    (measure_ne_top_of_subset (test_subset p) Interior.finite_M)
    (measure_ne_top_of_subset (subset_union_right.trans s) n)] at t
  exact mul_lt_mul_of_pos_left
    ((lt_add_of_pos_right _ (layer_pos u)).trans_le t) (by positivity)

public theorem vary_prime {Q : ℕ → ℕ} (h : 0 < p) (u : Tendsto Q atTop atTop)
    (v : ∀ n, (Q n).Prime) :
    Tendsto (fun n ↦ value (p * Q n)) atTop (𝓝[≠] value p) := by
  have l : Tendsto (fun n ↦ Q n * p) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right _ h) u
  have t := (prime_track h u v).sub (compare_squares.comp l)
  rw [sub_zero] at t
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n ↦
    (value_lt h (v n).one_lt).ne'⟩
  apply t.congr
  intro n
  rw [Function.comp_apply,value,Nat.mul_comm p,sub_sub_cancel]

variable {ι : Type} {J A : ι → ℕ}

public theorem Attained.limit (h : Attained J A) :
    ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
      Tendsto (fun n i ↦ difference (M n + J i)) atTop (𝓝 (fun i ↦ value (A i))) := by
  obtain ⟨M,e,t⟩ := h.track
  refine ⟨M,e,tendsto_pi_nhds.mpr (fun i ↦ ?_)⟩
  have y := profile
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (M n) (J i)) e) (t i)
  rw [result,ite_eq_right (h.pos i).ne'] at y
  exact y

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
