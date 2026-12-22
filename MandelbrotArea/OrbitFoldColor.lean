module

public import MandelbrotArea.OrbitFoldGap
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
# A finite packing bound on pairs of nearby records
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

/-- Any two points carrying the same element of the finite set are close. -/
public lemma coloring (s : InfiniteReturns c) (r : 0 < R) :
    ∃ (t : Finset ℂ) (φ : ℕ → ℂ), (∀ i, φ i ∈ t) ∧
      ∀ i j, φ i = φ j → dist (critical i c) (critical j c) ≤ R := by
  obtain ⟨T,_,fin,h⟩ := (orbitSet_compact s).finite_cover_balls (half_pos r)
  have W (i : ℕ) : ∃ x ∈ T, dist (critical i c) x < R/2 := by
    simpa only [Set.mem_iUnion,exists_prop,mem_ball] using h (start_mem c i)
  choose φ t D using W
  refine ⟨fin.toFinset,φ,fun i ↦ fin.mem_toFinset.mpr (t i),fun i j e ↦ ?_⟩
  apply (dist_triangle_right _ _ (φ j)).trans
  have b := D i
  rw [e] at b
  linarith only [b,D j]

/-- In a block with too many records, two end in the same small ball. -/
public lemma collide (s : InfiniteReturns c) (r : 0 < R) (h : 1 < v) :
    ∃ M₀ p : ℕ, 0 < p ∧ (4:ℝ)^M₀ ≤ v^p ∧
      ∀ i m (f : ℕ → ℝ), M₀ < (records f m (m+p)).card →
        ∃ n l : ℕ, m < n ∧ 0 < l ∧ l ≤ p ∧ RecordAt f n ∧ RecordAt f (n+l) ∧
          dist (critical (i+n) c) (critical (i+n+l) c) ≤ R := by
  obtain ⟨t,φ,b,D⟩ := coloring s r
  obtain ⟨p,q⟩ := pow_unbounded_of_one_lt ((4:ℝ)^t.card) h
  have g : p ≠ 0 := by
    rintro rfl
    rw [pow_zero] at q
    exact not_le_of_gt q (one_le_pow₀ (by norm_num))
  refine ⟨t.card,p,Nat.pos_of_ne_zero g,q.le,fun i m f a ↦ ?_⟩
  by_contra z
  refine not_le_of_gt a (Finset.card_le_card_of_injOn (fun n ↦ φ (i+n))
    (fun n _ ↦ b _) ?_)
  have w : ∀ n ∈ records f m (m+p), ∀ j ∈ records f m (m+p), n < j →
      φ (i+n) ≠ φ (i+j) := by
    intro n N j J u E
    simp only [records,Finset.mem_filter,Finset.mem_Ioc] at N J
    apply z
    refine ⟨n,j-n,N.1.1,by omega,by omega,N.2,?_⟩
    rw [Nat.add_sub_of_le u.le, Nat.add_assoc i n,Nat.add_sub_of_le u.le]
    exact ⟨J.2,D _ _ E⟩
  intro n N j J u
  rcases lt_trichotomy n j with a'|a'|a'
  · exact False.elim (w n N j J a' u)
  · exact a'
  exact False.elim (w j J n N a' u.symm)
end OrbitFold
end
end MandelbrotArea.Periods
