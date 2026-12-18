module

public import MandelbrotArea.RadialSumDivergence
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

/-!
# The weighted divisor sums from arbitrarily high periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

open Finset

public lemma split_divisors (h : q.Prime) (l : n < q) (p : 0 < n) :
    (q*n).divisors = n.divisors ∪ n.divisors.image (q * ·) ∧
      Disjoint n.divisors (n.divisors.image (q * ·)) := by
  have a := h.pos
  have z : q*n ≠ 0 := (Nat.mul_pos a p).ne'
  constructor
  · ext x
    rw [Finset.mem_union,Finset.mem_image,Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · intro e
      by_cases k : q ∣ x
      · obtain ⟨i,rfl⟩ := k
        exact Or.inr ⟨i,Nat.mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_iff_left a).mp e.1,p.ne'⟩,rfl⟩
      · exact Or.inl ⟨(h.coprime_iff_not_dvd.mpr k).symm.dvd_of_dvd_mul_left e.1,p.ne'⟩
    · rintro (e | ⟨x,d,rfl⟩)
      · exact ⟨dvd_trans e.1 (Nat.dvd_mul_left _ _),z⟩
      · exact ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp d).1,z⟩
  · apply Finset.disjoint_left.mpr
    intro x e d
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp d
    exact l.not_ge (Nat.le_of_dvd p (dvd_trans (Nat.dvd_mul_right _ _) (Nat.mem_divisors.mp e).1))

/-- The second argument is the new prime factor of the periods. -/
@[expose] public def high (m q : ℕ) :=
  -(q:ℂ) * ∑ p ∈ m.divisors, (p:ℂ) * shell (q*p) (m/p)

@[expose] public def weighted (m : ℕ) :=
  ∑ p ∈ m.divisors, (p:ℝ) * area p

public theorem shift (h : q.Prime) (l : n < q) (p : 0 < n) :
    high n q = ∑ d ∈ n.divisors, (d:ℂ) * shell d (q*(n/d)) := by
  have a := h.pos
  have c : ∑ i ∈ (q*n).divisors, (i:ℂ) * shell i (q*n/i) = 0 :=
    sample_cancellation (Nat.mul_pos a p)
  obtain ⟨e,b⟩ := split_divisors h l p
  rw [e,sum_union b,sum_image (fun _ _ _ _ y ↦ Nat.mul_left_cancel a y)] at c
  have u : (∑ i ∈ n.divisors, (i:ℂ) * shell i (q*n/i)) =
      ∑ d ∈ n.divisors, (d:ℂ) * shell d (q*(n/d)) := by
    exact sum_congr rfl fun d w ↦ by rw [Nat.mul_div_assoc _ (Nat.mem_divisors.mp w).1]
  rw [u] at c
  simp only [Nat.cast_mul,Nat.mul_div_mul_left _ _ a,mul_assoc,← mul_sum] at c
  rw [high,neg_mul]
  exact (eq_neg_of_add_eq_zero_left c).symm

public theorem high_limit (n : ℕ) {Q : ℕ → ℕ}
    (h : ∀ i, (Q i).Prime) (l : Tendsto Q atTop atTop) :
    Tendsto (fun i ↦ high n (Q i)) atTop (𝓝 (weighted n:ℂ)) := by
  by_cases p : n = 0
  · simp [high,weighted,p]
  have y := Nat.pos_of_ne_zero p
  unfold weighted
  rw [Complex.ofReal_sum]
  have a : Tendsto (fun i ↦ ∑ d ∈ n.divisors, (d:ℂ) * shell d (Q i*(n/d))) atTop
      (𝓝 (∑ d ∈ n.divisors, ((d*area d:ℝ):ℂ))) := by
    refine tendsto_finsetSum _ fun d w ↦ ?_
    have z := (Nat.mem_divisors.mp w).1
    have j := Nat.div_pos (Nat.le_of_dvd y z) (Nat.pos_of_dvd_of_pos z y)
    have r : Tendsto (fun i ↦ Q i * (n/d)) atTop atTop :=
      tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_right _ j) l
    rw [Complex.ofReal_mul,Complex.ofReal_natCast]
    exact ((shell_limit d).comp r).const_mul _
  apply a.congr'
  filter_upwards [l.eventually (eventually_gt_atTop n)] with i e
  exact (shift (h i) e y).symm

end
end MandelbrotArea.Periods.RadialSum
