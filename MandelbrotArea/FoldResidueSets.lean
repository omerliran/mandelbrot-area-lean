module

public import MandelbrotArea.FoldResidueBridge
import Mathlib.Tactic.TFAE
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Compact sets defined by the divisibility of orbit times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace FoldResidue
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}
open OrbitFold
variable {U V₀ U' V' : Set ℂ} {q' : ℕ}

/-- The two compact sets use only divisibility of orbit times, so
there is no choice of charts in the definitions. -/
@[expose] public def phase (c : ℂ) (q : ℕ) :=
  closure {x | ∃ i : ℕ, q ∣ i+1 ∧ critical i c = x}

@[expose] public def rest (c : ℂ) (q : ℕ) :=
  closure {x | ∃ i : ℕ, ¬q ∣ i+1 ∧ critical i c = x}

public lemma parts (s : InfiniteReturns c) (t : 1 < q) :
    IsCompact (phase c q) ∧ IsCompact (rest c q) ∧
      (phase c q).Nonempty ∧ (rest c q).Nonempty := by
  have X : phase c q ⊆ orbitSet c :=
    closure_minimal (by rintro _ ⟨i,_,rfl⟩;exact start_mem c i) isClosed_closure
  have Y : rest c q ⊆ orbitSet c :=
    closure_minimal (by rintro _ ⟨i,_,rfl⟩;exact start_mem c i) isClosed_closure
  have v : q ∣ q-1+1 := by rw [Nat.sub_add_cancel t.le]
  exact ⟨(orbitSet_compact s).of_isClosed_subset isClosed_closure X,
    (orbitSet_compact s).of_isClosed_subset isClosed_closure Y,
    ⟨_,subset_closure ⟨q-1,v,rfl⟩⟩,
    _,subset_closure ⟨0,fun e ↦ t.not_ge (Nat.le_of_dvd one_pos e),rfl⟩⟩

public lemma peak_iff :
    Peak c q A ↔ ∀ x ∈ phase c q, ‖x‖ ≤ A := by
  constructor
  · intro Z
    have b : phase c q ⊆ {x | ‖x‖ ≤ A} := by
      apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
      rintro _ ⟨i,p,rfl⟩
      exact Z i p
    exact fun _ a ↦ b a
  exact fun h i p ↦ h _ (subset_closure ⟨i,p,rfl⟩)
end FoldResidue
end
end MandelbrotArea.Periods
