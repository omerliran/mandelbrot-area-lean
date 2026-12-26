module

public import MandelbrotArea.BoundaryTrailAutomatic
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
# Nested finite return disks and their physical images
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes}

/-- A target circle with room on both sides of it. -/
public structure Slice (b : Sizes) (s : ℝ) : Prop where
  inner : b.r < s
  outer : s < 1

public lemma Slice.pos (w : Slice b s) : 0 < s := b.inner.trans w.inner

public lemma Slice.small (w : Slice b s) : s^2 < 1 :=
  pow_lt_one₀ w.pos.le w.outer (by decide)

public lemma Slice.disk (w : Slice b s) : closedBall (0:ℂ) (s^2) ⊆ disk :=
  closedBall_subset_ball w.small

/-- A closed target subdisk and successive pullbacks inside the open source. -/
@[expose] public def layer (m : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ) (s : ℝ) : ℕ → Set ℂ
  | 0 => φ '' closedBall 0 (s^2)
  | j+1 => (ψ '' disk) ∩ normalized m x ⁻¹' layer m x ψ φ s j

/-- The same sets in the coordinates of the target chart. -/
@[expose] public def coords (m : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ) (s : ℝ) (j : ℕ) :=
  disk ∩ φ ⁻¹' layer m x ψ φ s j

/-- The univalent inverses after the first quadratic step, including
at residue zero the ordinary map back to physical coordinates. -/
public structure Legs (m : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ) (G : ℕ → ℂ → ℂ) : Prop where
  first : G 0 = physical m x ∘ φ
  chart : ∀ i ≤ m, DiskMap (G i) (G i '' disk)
  range : ∀ i, 0 < i → i ≤ m →
    G i '' disk = (quad x)^[i] '' (physical m x '' (ψ '' disk))
  lift : ∀ i, 0 < i → i ≤ m → ∀ w ∈ disk,
    (quad x)^[m+1-i] (G i w) = physical m x (φ w)

/-- The physical disk at one residue and pullback depth. -/
@[expose] public def piece (m : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ)
    (s : ℝ) (G : ℕ → ℂ → ℂ) (i j : ℕ) :=
  G i '' coords m x ψ φ s j

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
