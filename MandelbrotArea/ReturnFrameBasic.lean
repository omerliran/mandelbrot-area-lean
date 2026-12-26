module

public import MandelbrotArea.WindowTransferRegions
public import MandelbrotArea.SimpleLift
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
# Normalized return disks with finite itineraries
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}

/-- The return in the coordinate whose quadratic coefficient is one.
Its values are used only where the scaling factor is nonzero. -/
@[expose] public def normalized (m : ℕ) (x Z : ℂ) : ℂ :=
  dyn x m * (quad x)^[m+1] (Z / dyn x m)

/-- Undo the scaling in the normalized dynamical plane. -/
@[expose] public def physical (m : ℕ) (x Z : ℂ) : ℂ := Z / dyn x m

/-- Strict windows and their weak boundary limits use the same constants.
The square of the radius bounds the source in target coordinates. -/
public structure Sizes where
  L : ℝ
  T : ℝ
  σ : ℝ
  r : ℝ
  pos : 0 < L
  physical_pos : 0 < T
  lower : 0 < σ
  inner : 0 < r
  upper : r < 1

/-- The physical tower and two centered charts of a normalized return. -/
public structure Frame (m : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ) : Prop where
  ne : dyn x m ≠ 0
  source : DiskMap ψ (ψ '' disk)
  target : DiskMap φ (φ '' disk)
  zero : ψ 0 = 0
  equation : ∀ w ∈ disk, normalized m x (ψ w) = φ (w^2)
  tower : ∀ i j : ℕ, 0 < i → i < j → j ≤ m →
    Disjoint ((quad x)^[i] '' (physical m x '' (ψ '' disk)))
      ((quad x)^[j] '' (physical m x '' (ψ '' disk)))
  outside : ∀ i : ℕ, 0 < i → i ≤ m →
    Disjoint ((quad x)^[i] '' (physical m x '' (ψ '' disk))) (physical m x '' (φ '' disk))

/-- Strict bounds on the charts. Disjointness in Frame concerns open
sets. One can shrink the charts before moving the parameter. -/
public structure Strict (b : Sizes) (m n : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ) : Prop where
  base : Frame m x ψ φ
  param : ‖x‖ < 4
  src : b.σ < ‖deriv ψ 0‖
  tgt : b.σ < ‖deriv φ 0‖
  bounded : ∀ z ∈ closure (φ '' disk), ‖z‖ < b.L
  original : ∀ z ∈ closure (φ '' disk), ‖z‖ < b.T * ‖dyn x m‖
  collar : closure (ψ '' disk) ⊆ φ '' ball 0 (b.r^2)
  visits : ∀ j ≤ n, (mark m j).eval x ∈ ψ '' disk

/-- At the limit the last mark may leave the open source. All preceding
marks still have a uniform margin in the source chart. -/
public structure Weak (b : Sizes) (m n : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ) : Prop where
  base : Frame m x ψ φ
  param : ‖x‖ ≤ 4
  src : b.σ ≤ ‖deriv ψ 0‖
  tgt : b.σ ≤ ‖deriv φ 0‖
  bounded : ∀ z ∈ φ '' disk, ‖z‖ ≤ b.L
  original : ∀ z ∈ φ '' disk, ‖z‖ ≤ b.T * ‖dyn x m‖
  collar : ψ '' disk ⊆ φ '' closedBall 0 (b.r^2)
  early : ∀ j < n, (mark m j).eval x ∈ ψ '' closedBall 0 b.r
  last : (mark m n).eval x ∈ φ '' closedBall 0 (b.r^2)

/-- Parameters admitting a strict witness of the specified depth. -/
@[expose] public def admits (b : Sizes) (m n : ℕ) : Set ℂ :=
  {x | ∃ ψ φ, Strict b m n x ψ φ}

/-- A witness fails to carry this many further iterates in the open source. -/
@[expose] public def Exits (m n J : ℕ) (x : ℂ) (ψ : ℂ → ℂ) : Prop :=
  ∃ t ≤ J, (mark m (n+t)).eval x ∉ ψ '' disk

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
