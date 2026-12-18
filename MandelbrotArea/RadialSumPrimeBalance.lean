module

public import MandelbrotArea.RadialSumLinearPart
public import MandelbrotArea.ThirdMoment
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
/-!
# The nonlinear balance at every prime period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open scoped Classical

public lemma prime_order (h : q.Prime) (v : w ∈ nontrivial q) :
    orderOf w = q := by
  obtain ⟨a,d⟩ := divisors h.pos v
  exact (h.eq_one_or_self_of_dvd _ d).resolve_left a.ne'

public theorem prime_tangents (h : q.Prime) :
    (∑ U ∈ Collar.block q, inherited U) = π / (2 * (q:ℝ)^3) := by
  have a : (∑ w ∈ nontrivial q, π * slope w / (q:ℝ)^4) =
      ∑ U ∈ Collar.block q, inherited U := by
    apply Finset.sum_of_injOn (satellite first)
    · intro x e y g l
      have v := distinct (a₁:=(first,⟨x,(divisors h.pos e).1⟩))
        (a₂:=(first,⟨y,(divisors h.pos g).1⟩)) l
      exact congrArg (fun t : Edge ↦ t.2.val) v
    · intro w e
      obtain ⟨_,b⟩ := contact first ⟨w,(divisors h.pos e).1⟩
      apply Collar.mem_block.mpr
      exact b.periods.trans (by rw [first_period,one_mul]; exact prime_order h e)
    · intro U e g
      apply inherited_zero
      rintro ⟨⟨V,w⟩,rfl⟩
      obtain ⟨_,b⟩ := contact V w
      have t := (Collar.mem_block.mp e).symm.trans b.periods
      have d : orderOf w.val ∣ q := ⟨period V,t.trans (Nat.mul_comm _ _)⟩
      have r := (h.eq_one_or_self_of_dvd _ d).resolve_left w.property.ne'
      have s : V = first := by
        apply only_first.mp
        rw [r] at t
        exact Nat.eq_of_mul_eq_mul_right h.pos (t.symm.trans (one_mul _).symm)
      subst V
      exact g ⟨w.val,(power h.pos).mpr ⟨w.property,d⟩,rfl⟩
    · intro w e
      let v : Turn := ⟨w,(divisors h.pos e).1⟩
      change π * slope w / (q:ℝ)^4 = inherited (target (first,v))
      rw [inherited_edge,along,ite_eq_left rfl,transport,first_linear,weight,
        show orderOf v.val = q from prime_order h e]
      change π * slope w / (q:ℝ)^4 = 1/(q:ℝ)^4 * (π * slope w)
      ring
  rw [← a,← Finset.sum_div,← Finset.mul_sum,slope_sum h.one_lt]
  have p : 0 < (q:ℝ) := by exact_mod_cast h.pos
  field_simp

public theorem prime_correction (h : q.Prime) :
    (∑ U ∈ Collar.block q, correction U) = area q - π/(2*(q:ℝ)^3) := by
  simp_rw [correction_eq]
  rw [Finset.sum_sub_distrib,prime_tangents h,Collar.area_block]
  congr 1
  apply Finset.sum_congr rfl
  intro U e
  apply ite_eq_right
  intro t
  exact h.ne_one ((Collar.mem_block.mp e).symm.trans (only_first.mpr t))

public theorem two_correction :
    (∑ U ∈ Collar.block 2, correction U) = 0 := by
  rw [prime_correction Nat.prime_two,area,layer_two,Interior.bulb_area]
  norm_num

public theorem three_correction :
    (∑ U ∈ Collar.block 3, correction U) = Three.third - π/54 := by
  rw [prime_correction Nat.prime_three,Three.third_eq]
  norm_num

end Affine

end
end MandelbrotArea.Periods.RadialSum
