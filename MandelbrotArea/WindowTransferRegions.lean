module

public import MandelbrotArea.WindowTransferAmple
public import MandelbrotArea.WindowTransferItinerary
public import MandelbrotArea.WindowTransferRatio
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
# Pointwise coverage from finite return disks and paths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N K : ℕ} {D E V : Set ℂ} {x y z a c : ℂ} {L δ : ℝ} {P Q : ℂ[X]}

/-- Geometric input. The path tests on the frontier require only
local representatives agreeing up to homotopy in a punctured plane.
The return disks need not vary continuously with x. -/
public structure Region (m n : ℕ) (c : ℂ) (D : Set ℂ) (L δ : ℝ) : Prop where
  mem : c ∈ D
  op : IsOpen D
  conn : IsPreconnected D
  bd : Bornology.IsBounded D
  pieces : ∀ x ∈ D, ∃ U V, Itinerary m n x U V L
  carry : Carry m D
  last : ∀ i < n, ∀ x ∈ frontier D, δ ≤ ‖(mark m n).eval x - (mark m i).eval x‖
  firstPaths : ∀ j, 2 ≤ j → j ≤ n →
    RatioCarry (frontier D) (mark m 1).eval (mark m j).eval
  endPaths : ∀ i < n, i*2 ≤ n →
    RatioCarry (frontier D) (mark m i).eval (mark m n).eval

public theorem Region.window (u : Region m n c D L δ) : Window m n c D L δ := by
  refine ⟨u.mem,u.op,u.conn,u.bd,?_,u.carry,?_,?_,u.last,?_,?_⟩
  · intro x i
    obtain ⟨_,_,h⟩ := u.pieces x i
    exact h.marked
  · intro j p x i
    obtain ⟨_,_,h⟩ := u.pieces x i
    exact h.single p.le
  · intro x i j p
    obtain ⟨_,_,h⟩ := u.pieces x i
    exact h.bounded p
  · exact fun j p q => log_ratio (u.firstPaths j p q)
  · exact fun i p q => log_ratio (u.endPaths i p q)

/-- The same finite list of return lengths works at all periods.
There is no assumption of straightening, of a designated center, or
of a degree bound on the moving parameter equations. -/
public theorem regions_suffice (l : 0 < L) (d : 0 < δ) (u : 0 < k) :
    ∃ N : ℕ, k ≤ N ∧ ∀ c : ℂ,
      (∃ᶠ m : ℕ in atTop, ∃ W : ℕ → Set ℂ,
        (∀ j, k ≤ j → j ≤ N → Region m j c (W j) L δ) ∧
        ∀ i j, k ≤ i → i ≤ j → j ≤ N → W j ⊆ W i) → Ample c := by
  obtain ⟨N,b,h⟩ := finite_coverage l d u
  refine ⟨N,b,fun c s => h c (s.mono ?_)⟩
  rintro m ⟨W,g,v⟩
  exact ⟨W,fun j p q => (g j p q).window,v⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
