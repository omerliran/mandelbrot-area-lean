module

public import MandelbrotArea.FoldResidueOff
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
# Close opposite pairs have both visit times divisible by the period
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

/-- A uniform threshold for a period, including both orders of the pair. -/
@[expose] public def Fence (c : ℂ) (q : ℕ) (r : ℝ) :=
  ∀ i j : ℕ, ‖critical i c+critical j c‖ < r → q ∣ i+1 ∧ q ∣ j+1

public lemma fences (s : InfiniteReturns c) (h : Level c q U V₀) :
    ∃ r : ℝ, 0 < r ∧ Fence c q r := by
  have a (n : ℕ) (l : n ≤ q) : ∃ r : ℝ, 0 < r ∧ ∀ i, 0 < i → i < n →
      ∀ x ∈ orbitSet c ∩ tile c q U i, ∀ y ∈ orbitSet c, r ≤ ‖x+y‖ := by
    induction n with
    | zero => exact ⟨1,zero_lt_one,fun _ _ t ↦ False.elim (Nat.not_lt_zero _ t)⟩
    | succ n ih =>
      obtain ⟨r,e,d⟩ := ih (by omega)
      by_cases t : 0 < n
      · obtain ⟨R,E,D⟩ := tile_gap s h t l
        refine ⟨min r R,lt_min e E,fun i u g x X y Y ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g) with v|v
        · exact (min_le_left ..).trans (d i u v x X y Y)
        subst i
        exact (min_le_right ..).trans (D x X y Y)
      exact ⟨r,e,fun i u g ↦ False.elim (by omega)⟩
  obtain ⟨r,e,d⟩ := a q le_rfl
  have D (i j : ℕ) (u : ‖critical i c+critical j c‖ < r) : q ∣ i+1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra J
    have z : critical i c ∈ tile c q U ((i+1)%q) := by
      have w := h.visit (i+1)
      rwa [iterate_succ_apply,show quad c 0 = c by simp [quad],← critical_eq] at w
    exact u.not_ge (d _ (Nat.pos_of_ne_zero J) (Nat.mod_lt _ h.pos)
      _ ⟨start_mem c i,z⟩ _ (start_mem c j))
  exact ⟨r,e,fun i j E ↦ ⟨D i j E,D j i (by rwa [add_comm])⟩⟩
end FoldResidue
end
end MandelbrotArea.Periods
