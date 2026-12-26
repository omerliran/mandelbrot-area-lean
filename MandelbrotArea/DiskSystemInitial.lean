module

public import MandelbrotArea.DiskSystemBasic
public import MandelbrotArea.SimpleDichotomy
public import MandelbrotArea.InfiniteReturns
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
# A separated physical restriction and its normalized charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- A restriction with separated intermediate images. The final target
itself, and not just the filled part, avoids those images. -/
public structure ApartReturn (m : ℕ) (c : ℂ) (U V : Set ℂ) : Prop where
  returnMap : QuadraticLike ((quad c)^[m+1]) U V
  tower : ∀ i j : ℕ, 0 < i → i < j → j ≤ m →
    Disjoint ((quad c)^[i] '' U) ((quad c)^[j] '' U)
  outside : ∀ i : ℕ, 0 < i → i ≤ m → Disjoint ((quad c)^[i] '' U) V

/-- An initial normalized restriction carrying the entire critical orbit
at the chosen period. The chart bounds are allowed to depend on the period. -/
public structure Full (b : Sizes) (m : ℕ) (c : ℂ) (ψ φ : ℂ → ℂ) : Prop where
  all : ∀ n, Strict b m n c ψ φ

public lemma Full.weak (h : Full b m c ψ φ) (n : ℕ) : Weak b m n c ψ φ := (h.all n).weak

public lemma Full.base (h : Full b m c ψ φ) : Frame m c ψ φ := (h.all 0).base

public lemma Full.visits (h : Full b m c ψ φ) (j : ℕ) : (mark m j).eval c ∈ ψ '' disk :=
  (h.all j).visits j le_rfl

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
