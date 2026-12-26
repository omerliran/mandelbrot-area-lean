module

public import MandelbrotArea.PrimaryLiftBasic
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
# Primary pulls on the punctured marked plane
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
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}

/-- The first m+1 critical orbit marks, starting at zero. -/
@[expose] public def labels (m : ℕ) (c : ℂ) : Set ℂ :=
  {x | ∃ i ≤ m, (quad c)^[i] 0 = x}

/-- Paths with the prescribed endpoints whose open part misses M.
The endpoint directions may vary in a homotopy. -/
@[expose] public def freePaths (M : Set ℂ) (a z : ℂ) : Set C(I,ℂ) :=
  {γ | γ 0 = a ∧ γ 1 = z ∧ ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M}

/-- Homotopy keeping both endpoints fixed and the open part off M. -/
@[expose] public def Same (M : Set ℂ) (γ η : C(I,ℂ)) : Prop :=
  JoinedIn (freePaths M (γ 0) (γ 1)) γ η

/-- A marked path can have equal endpoints. -/
@[expose] public def Horizontal (M : Set ℂ) (γ : C(I,ℂ)) : Prop :=
  γ 0 ∈ M ∧ γ 1 ∈ M ∧ γ ∈ freePaths M (γ 0) (γ 1)

/-- The change of the last critical value is supported in a compact
subset of the given open disk. -/
public structure Push (m : ℕ) (c : ℂ) (D : Set ℂ) (P : ℂ ≃ₜ ℂ) : Prop where
  value : P ((quad c)^[m+1] 0) = 0
  support : ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ z ∉ K, P z = z

/-- Project an upstairs path by the polynomial followed by the push. -/
@[expose] public def projectPath (c : ℂ) (P : ℂ ≃ₜ ℂ) (η : C(I,ℂ)) : C(I,ℂ) :=
  ⟨fun t => P (quad c (η t)),P.continuous.comp ((continuousOn_univ.mp
    (iterate_entire c 1).continuousOn).comp η.continuous)⟩

/-- A single pull with primary endpoints after the extra inverse
marks have been filled. -/
public structure Primary (m : ℕ) (c : ℂ) (P : ℂ ≃ₜ ℂ) (γ η : C(I,ℂ)) : Prop where
  start : Horizontal (labels m c) γ
  finish : Horizontal (labels m c) η
  lift : ∃ ρ, Same (labels m c) ρ η ∧ Same (labels m c) (projectPath c P ρ) γ

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
