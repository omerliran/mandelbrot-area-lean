module

public import MandelbrotArea.SurgeryHolomorphicUniversal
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

/-!
# Independent holomorphic tests in all return classes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response


variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding

open Obstruction MandelbrotArea.Univalent
open ExteriorKernel
namespace HolomorphicTests
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public lemma select (h : DiffContOnCl ℂ f (ball 0 5)) (q j : ℕ) :
    ∃ B, Family (fun k ↦ if k%q=j then f else 0) B := by
  obtain ⟨B,b⟩ := (isCompact_closedBall (0:ℂ) 5).exists_bound_of_continuousOn
    h.continuousOn_ball
  refine ⟨max B 0,?_,?_⟩
  · intro n
    split
    · exact h
    exact diffContOnCl_const
  intro n z g
  split
  · exact (b z (sphere_subset_closedBall g)).trans (le_max_left _ _)
  · simpa only [Pi.zero_apply,norm_zero] using (le_max_right B 0)

public theorem test_value (s : InfiniteReturns c) (e : 0 < δ) (h : Witness c δ N S)
    {L : Dual} (b : Realizes c N S L) (v : Level c q U V) (p : IsPrimitiveRoot t q)
    (y : DiffContOnCl ℂ f (ball 0 5)) (j : ℕ) :
    L (fiber q j (fun i ↦ f (critical i c))) = predicted c t q j f := by
  obtain ⟨B,r⟩ := select y q j
  have k := value s.exceptional_mem.1 r (Obstruction.law s e h b)
  rw [funext (single c f q j)] at k
  have u := TurningGap.value_periodic s e h b v p
    (fun i ↦ ∑' n : ℕ, if (i+n)%q=j then row c f n 0 else 0)
  have a : fiber q j (fun i ↦ f (critical i c)) =
      (fun i ↦ (if i%q=j then f else (0:ℂ → ℂ)) (critical i c)) := by
    ext1 i
    by_cases l : i%q=j <;> simp [fiber,l]
  rw [a,k]
  exact u

public theorem joint (s : InfiniteReturns c) (v : Level c q U V) (p : IsPrimitiveRoot t q)
    (φ : ℕ → ℂ → ℂ) (a : ∀ j < q, DiffContOnCl ℂ (φ j) (ball 0 5))
    (g : ∀ i, ‖φ (i%q) (critical i c)‖ ≤ 1) :
    optimalCost c * (∑ j ∈ Finset.range q, ‖predicted c t q j (φ j)‖) ≤ 1 := by
  apply ExteriorKernel.sharp s (fun j i ↦ φ j (critical i c)) _ g
  intro δ N S L e y l j d
  exact test_value s e y l v p (a j d) j
end HolomorphicTests
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
