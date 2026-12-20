module

public import MandelbrotArea.RadialSumQuadraticValue
public import MandelbrotArea.RadialSumCandidateForm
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
# The field operations and zeta values used in the finite expression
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

open Candidate.Swarm

/-- Real-valued expressions in the swarm grammar. -/
@[expose] public def Expressible (x : ℝ) :=
  ∃ e : ClosedForm, e.valid ∧ e.value = (x:ℂ)

public lemma Expressible.nat (p : ℕ) : Expressible (p : ℝ) :=
  ⟨.rational p,trivial,by simp [ClosedForm.value]⟩

public lemma Expressible.pi : Expressible π := ⟨.pi,trivial,rfl⟩
public lemma Expressible.one : Expressible 1 := by simpa using nat 1
public lemma Expressible.two : Expressible 2 := by simpa using nat 2

public lemma Expressible.add (a : Expressible x) (b : Expressible y) : Expressible (x+y) := by
  obtain ⟨e,h,E⟩ := a
  obtain ⟨f,j,F⟩ := b
  exact ⟨.add e f,⟨h,j⟩,by rw [ClosedForm.value,E,F,Complex.ofReal_add]⟩

public lemma Expressible.sub (a : Expressible x) (b : Expressible y) : Expressible (x-y) := by
  obtain ⟨e,h,E⟩ := a
  obtain ⟨f,j,F⟩ := b
  exact ⟨.sub e f,⟨h,j⟩,by rw [ClosedForm.value,E,F,Complex.ofReal_sub]⟩

public lemma Expressible.mul (a : Expressible x) (b : Expressible y) : Expressible (x*y) := by
  obtain ⟨e,h,E⟩ := a
  obtain ⟨f,j,F⟩ := b
  exact ⟨.mul e f,⟨h,j⟩,by rw [ClosedForm.value,E,F,Complex.ofReal_mul]⟩

public lemma Expressible.div (a : Expressible x) (b : Expressible y) (p : y ≠ 0) :
    Expressible (x/y) := by
  obtain ⟨e,h,E⟩ := a
  obtain ⟨f,j,F⟩ := b
  exact ⟨.div e f,⟨h,j,by rw [F]; exact Complex.ofReal_ne_zero.mpr p⟩,
    by rw [ClosedForm.value,E,F,Complex.ofReal_div]⟩

public lemma express_zeta (e : 1 < p) : Expressible (zeta p) := by
  have a : (p:ℂ) ≠ 1 := by exact_mod_cast e.ne'
  refine ⟨.zeta (.rational p),⟨trivial,?_⟩,?_⟩
  · simpa [ClosedForm.value] using a
  simp [ClosedForm.value,zeta_cast e]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
