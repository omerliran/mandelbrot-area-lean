module

public import MandelbrotArea.DiskSystemApplication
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
# A full tower and the compact sets at its residues
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}

/-- A full separated return and one choice of interior circle
and intermediate charts. -/
public structure Tower (b : Sizes) (m : ℕ) (c : ℂ) (ψ φ : ℂ → ℂ) (s : ℝ)
    (G : ℕ → ℂ → ℂ) : Prop where
  full : Full b m c ψ φ
  slice : Slice b s
  legs : Legs m c ψ φ G

/-- The primary compact set at this residue. -/
@[expose] public def core (m : ℕ) (c : ℂ) (ψ φ : ℂ → ℂ) (s : ℝ)
    (G : ℕ → ℂ → ℂ) (i : ℕ) : Set ℂ :=
  ⋂ j, piece m c ψ φ s G i j

@[expose] public def cores (m : ℕ) (c : ℂ) (ψ φ : ℂ → ℂ) (s : ℝ)
    (G : ℕ → ℂ → ℂ) : Set ℂ :=
  ⋃ i ≤ m, core m c ψ φ s G i

/-- The closed set omitted by every inverse branch along a path.
It contains all critical values of every iterate. -/
public structure Omitted (c : ℂ) (K : Set ℂ) : Prop where
  closed : IsClosed K
  marks : ∀ j, critical j c ∈ K
  forward : MapsTo (quad c) K K

@[expose] public def Over (c : ℂ) (n : ℕ) (η γ : C(I,ℂ)) :=
  ∀ t, (quad c)^[n] (η t) = γ t

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
