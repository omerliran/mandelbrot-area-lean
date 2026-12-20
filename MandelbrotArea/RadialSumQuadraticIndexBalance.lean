module

public import MandelbrotArea.RadialSumQuadraticCycle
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# A two-cycle bound from the remaining repellers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

open Susceptibility Polynomial
variable {v : Turn} {a₀ b₀ : ℂ}

public lemma sink_cycle (t : Attracts c a n) (e : z ∈ cycleSet c a n) :
    z ∈ fixed c n ∧ mulAt c z n = mulAt c a n := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
  have h : IsPeriodicPt (quad c) n a := t.fix
  exact ⟨(fixed_iff t.pos).mpr (h.apply_iterate i).eq, weight_turn t.pos h.eq i⟩

public lemma other_nonnegative (t : Attracts c a n) (e : z ∈ fixed c n)
    (y : z ∉ cycleSet c a n) : 0 ≤ kernel (mulAt c z n) := by
  apply kernel_nonneg
  by_contra! g
  have w : Attracts c z n := ⟨t.pos,(fixed_iff t.pos).mp e,_,(state _ _ _).2,g⟩
  obtain ⟨i,l,d⟩ := t.same_orbit w
  exact y (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr l,d⟩)

public theorem index_balance (d : c ∈ layer (p*q)) (t : Attracts c a (p*q))
    (m : ExactMark c z p) (r : 1 < ‖mulAt c z p‖) :
    (p:ℝ)*kernel (mulAt c z p ^ q) + (↑(p*q:ℕ):ℝ)*kernel (mulAt c a (p*q))
      ≤ 2^(p*q) := by
  have b := Nat.pos_of_mul_pos_left t.pos
  have h := Nat.pos_of_mul_pos_right t.pos
  have e : Disjoint (cycleSet c z p) (cycleSet c a (p*q)) := by
    apply Finset.disjoint_left.mpr
    intro y u v
    have L := mulAt_small t
    rw [← (sink_cycle t v).2,(cycle_member m h b u).2,norm_pow] at L
    exact L.not_ge (one_le_pow₀ r.le)
  have f : (cycleSet c z p) ∪ (cycleSet c a (p*q)) ⊆ fixed c (p*q) := by
    intro y Y
    rcases Finset.mem_union.mp Y with A|B
    · exact (cycle_member m h b A).1
    exact (sink_cycle t B).1
  have g : c ∈ attracting := mem_iUnion.mpr ⟨_,d.1⟩
  rw [← kernel_sum g t.pos]
  have y := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z ↦ kernel (mulAt c z (p*q))) f
    (fun _ a₁ a₂ ↦ other_nonnegative t a₁ (fun b₁ ↦ a₂ (Finset.mem_union_right _ b₁)))
  rw [Finset.sum_union e,cycle_total m h b,Finset.sum_congr rfl
      (fun _ l ↦ congrArg kernel (sink_cycle t l).2),
    Finset.sum_const,cycle_card (sink_exact d t),nsmul_eq_mul] at y
  exact y

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
