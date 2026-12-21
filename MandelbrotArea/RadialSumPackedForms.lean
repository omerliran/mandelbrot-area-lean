module

public import MandelbrotArea.RadialSumPackedDiagonal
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
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
/-!
# Finite expressions in the radial sum grammar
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

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

open Candidate.Swarm

/-- The same finite grammar as the radial sum goal, allowing
intermediate complex values. -/
@[expose] public def Named (z : ℂ) : Prop := ∃ e : ClosedForm, e.valid ∧ e.value = z

public lemma named_real (x : ℝ) (h : Expressible x) : Named (x:ℂ) := h

public lemma named_nat (n : ℕ) : Named (n:ℂ) := by
  simpa using named_real _ (Expressible.nat n)

public lemma named_zero : Named 0 := by simpa using named_nat 0
public lemma named_one : Named 1 := by simpa using named_nat 1

public lemma named_algebraic (h : IsAlgebraic ℚ z) : Named z := ⟨.algebraic z h,trivial,rfl⟩

public lemma named_add (h : Named a) (k : Named b) : Named (a+b) := by
  obtain ⟨e,p,rfl⟩ := h
  obtain ⟨v,q,rfl⟩ := k
  exact ⟨.add e v,⟨p,q⟩,rfl⟩

public lemma named_sub (h : Named a) (k : Named b) : Named (a-b) := by
  obtain ⟨e,p,rfl⟩ := h
  obtain ⟨v,q,rfl⟩ := k
  exact ⟨.sub e v,⟨p,q⟩,rfl⟩

public lemma named_mul (h : Named a) (k : Named b) : Named (a*b) := by
  obtain ⟨e,p,rfl⟩ := h
  obtain ⟨v,q,rfl⟩ := k
  exact ⟨.mul e v,⟨p,q⟩,rfl⟩

public lemma named_div (h : Named a) (k : Named b) (p : b ≠ 0) : Named (a/b) := by
  obtain ⟨e,u,rfl⟩ := h
  obtain ⟨v,q,rfl⟩ := k
  exact ⟨.div e v,⟨u,q,p⟩,rfl⟩

public lemma named_pow (h : Named a) (n : ℕ) : Named (a^n) := by
  induction n with
  | zero => rw [pow_zero];exact named_one
  | succ n ih => rw [pow_succ];exact named_mul ih h

public lemma named_sum {Y : ι → ℂ} (I : Finset ι) (h : ∀ i ∈ I, Named (Y i)) :
    Named (∑ i ∈ I, Y i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact named_zero
  | @insert i I q ih =>
    rw [Finset.sum_insert q]
    exact named_add (h _ (Finset.mem_insert_self ..))
      (ih (fun j p ↦ h j (Finset.mem_insert_of_mem p)))

public lemma named_origin (i j : ℕ) : Named (origin i j:ℂ) := by
  rw [origin]
  split
  · exact named_real _ (Expressible.pi.div ((Expressible.nat i).add Expressible.one)
      (by positivity))
  rw [Complex.ofReal_zero]
  exact named_zero

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
