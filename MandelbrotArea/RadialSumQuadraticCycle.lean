module

public import MandelbrotArea.RadialSumQuadraticKernel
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
# The fixed point contribution of an exact cycle at every multiple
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

@[expose] public def cycleSet (c x : ℂ) (n : ℕ) : Finset ℂ :=
  (Finset.range n).image (point c x)

public lemma cycle_card (h : ExactMark c z p) :
    (cycleSet c z p).card = p := by
  have t : InjOn (point c z) ↑(Finset.range p) := by
    intro i s j t e
    rcases lt_trichotomy i j with a|a|a
    · exact (h.distinct a (Finset.mem_range.mp t) e).elim
    · exact a
    · exact (h.distinct a (Finset.mem_range.mp s) e.symm).elim
  rw [cycleSet,Finset.card_image_of_injOn t,Finset.card_range]

public lemma cycle_member (h : ExactMark c z p) (a : 0 < p) (b : 0 < q)
    (e : w ∈ cycleSet c z p) :
    w ∈ fixed c (p*q) ∧ mulAt c w (p*q) = mulAt c z p ^ q := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
  have m : IsPeriodicPt (quad c) p z := h.1
  refine ⟨(fixed_iff (Nat.mul_pos a b)).mpr ((m.apply_iterate i).mul_const q).eq,?_⟩
  rw [weight_pow (show point c (point c z i) p = point c z i from (m.apply_iterate i).eq),
    weight_turn a h.1]

public lemma cycle_total (h : ExactMark c z p) (a : 0 < p) (b : 0 < q) :
    ∑ y ∈ cycleSet c z p, kernel (mulAt c y (p*q)) =
      (p:ℝ)*kernel (mulAt c z p ^ q) := by
  rw [Finset.sum_congr rfl (fun _ e ↦ congrArg kernel (cycle_member h a b e).2),
    Finset.sum_const,cycle_card h,nsmul_eq_mul]

public lemma sink_exact (a : c ∈ layer n) (t : Attracts c z n) : ExactMark c z n := by
  refine ⟨t.fix,fun i u b e ↦ ?_⟩
  have h : IsPeriodicPt (quad c) i z := e
  have y := h.minimalPeriod_le u
  rw [layer_minimal a t] at y
  omega

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
