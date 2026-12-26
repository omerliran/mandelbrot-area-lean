module

public import MandelbrotArea.PrimaryLiftLifetime
public import MandelbrotArea.CommonReturnCenter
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
# Finite lifetime and moving labels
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
 {F : ℂ ≃ₜ ℂ}
  {α : I → ℂ} {R B : I → ℂ ≃ₜ ℂ}

/-- Finite lifetime for each starting path. -/
@[expose] public def Expires (m : ℕ) (c : ℂ) (P : ℂ ≃ₜ ℂ) : Prop :=
  ∀ {γ : C(I,ℂ)}, Horizontal (labels m c) γ →
    ∀ᶠ n in atTop, ∀ {η : C(I,ℂ)}, Pulls m c P γ n η → Peripheral (labels m c) η

/-- Postcomposition on paths. -/
@[expose] public def moved (F : ℂ ≃ₜ ℂ) (γ : C(I,ℂ)) : C(I,ℂ) :=
  ⟨fun t => F (γ t),F.continuous.comp γ.continuous⟩

/-- A placement of the ordered labels. -/
@[expose] public def Places (m : ℕ) (x y : ℂ) (F : ℂ ≃ₜ ℂ) : Prop :=
  ∀ i ≤ m, F ((quad x)^[i] 0) = (quad y)^[i] 0

/-- Distinct markings and the cyclic action of the pushed map. -/
public structure Cycles (m : ℕ) (c : ℂ) (P : ℂ ≃ₜ ℂ) : Prop where
  distinct : ∀ {i j : ℕ}, i ≤ m → j ≤ m → (quad c)^[i] 0 = (quad c)^[j] 0 → i = j
  cycle : ∀ i ≤ m, P (quad c ((quad c)^[i] 0)) = (quad c)^[(i+1)%(m+1)] 0

/-- Joint continuity of a family of plane homeomorphisms and their inverses. -/
public structure Motion (R : I → ℂ ≃ₜ ℂ) : Prop where
  direct : Continuous (fun z : I × ℂ => R z.1 z.2)
  back : Continuous (fun z : I × ℂ => (R z.1).symm z.2)

/-- Parameters with moving labels and moving pushes. No return charts
are required at the intermediate times. -/
public structure Track (m : ℕ) (α : I → ℂ) (B R : I → ℂ ≃ₜ ℂ) : Prop where
  cont : Continuous α
  carry : Motion B
  pushes : Motion R
  origin : B 0 = Homeomorph.refl ℂ
  places : ∀ t, Places m (α 0) (α t) (B t)
  cycles : ∀ t, Cycles m (α t) (R t)

/-- A disk containing the two ends of the push and no other labels. -/
public structure Pocket (m : ℕ) (c : ℂ) (D : Set ℂ) : Prop where
  round : Round D
  zero : (0:ℂ) ∈ D
  value : (quad c)^[m+1] 0 ∈ D
  avoids : ∀ i, 0 < i → i ≤ m → (quad c)^[i] 0 ∉ D

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
