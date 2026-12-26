module

public import MandelbrotArea.SingleCutDown

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compulsory vertices and the groups of edges they determine
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

/-- No shorter walk has these ordered endpoints. -/
@[expose] public def MinimumSteps {A : Type*} (R : A → A → Prop) (a : A) (n : ℕ)
    (z : A) : Prop :=
  ∀ ⦃l⦄, Steps R a l z → n ≤ l

/-- Every walk from a to z visits x before reaching the end. -/
@[expose] public def Compulsory {A : Type*} (R : A → A → Prop) (a z x : A) : Prop :=
  x ≠ z ∧ ¬ Away R x a z

/-- Possible last departures from x along a walk to z. -/
@[expose] public def exitsTo {A : Type*} (R : A → A → Prop) (z x : A) : Set A :=
  {y | R x y ∧ Away R x y z}

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
