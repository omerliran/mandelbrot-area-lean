module

public import MandelbrotArea.BoundaryTrailClasses
public import MandelbrotArea.BoundaryTrailSecond
public import MandelbrotArea.CommonReturnCarry
public import MandelbrotArea.CommonReturnTrailGlue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Deriving all marked paths and the coverage estimate from finite disk recovery
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {u : Ultrafilter ℂ}
  {P Q : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)}

/-- The early, terminal and central path comparison requirements all
follow from finite exit and the existence of weak disk witnesses. -/
public theorem automatic_paths (b : Sizes) (J : ℕ) :
    ∃ k : ℕ, 1 < k ∧ ∀ {m n : ℕ} {c : ℂ}, k ≤ n →
      (∀ x ∈ frontier (patch b m c n), Stops b m n J x) → Paths b m n c := by
  obtain ⟨k₁,e,a⟩ := automatic_carry b
  obtain ⟨k₂,r,h⟩ := starts_agree b J
  obtain ⟨k₃,v⟩ := second_paths b J
  refine ⟨k₁+k₂+k₃,by omega,?_⟩
  intro m n c q z
  have l : 2 ≤ n := by omega
  have w (x) (p : x ∈ frontier (patch b m c n)) : ∃ ψ φ, Weak b m n x ψ φ :=
    patch_weak (frontier_subset_closure p)
  refine ⟨a (by omega) (fun _ y => patch_weak (subset_closure y)),?_,v (by omega) w z⟩
  intro j p u
  exact ratio_carry (starts_persist l w z) (mark m 1).continuous (mark m j).continuous
    (fun x s => starts_nonempty l (w x s) (z x s))
    (fun x s => h (by omega) (z x s) j p u)

/-- Finite disk test for coverage. The threshold may be chosen above
any prescribed starting depth. All window and path conditions and all
root counts are consequences of these two geometric tests. -/
public theorem recovery_suffices (b : Sizes) (J l : ℕ) :
    ∃ k N : ℕ, l ≤ k ∧ k ≤ N ∧ ∀ c : ℂ,
      (∃ᶠ m : ℕ in atTop, c ∈ admits b m N ∧
        ∀ n, k ≤ n → n ≤ N → Recovery b m n J c) → Ample c := by
  obtain ⟨k,p,u⟩ := automatic_paths b J
  obtain ⟨N,q,h⟩ := frames_suffice b J (k := k+l) (by omega)
  refine ⟨k+l,N,by omega,q,fun c w => h c (w.mono ?_)⟩
  rintro m ⟨s,v⟩
  refine ⟨s,fun n y z => ⟨v n y z,u (by omega) ?_⟩⟩
  intro x a ψ φ g
  exact (v n y z).exits (admits_mono z s) a g

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
