module

public import MandelbrotArea.RootStepArrival
public import MandelbrotArea.DiskPairRoot
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact traces with two disjoint rails
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M K D U V : Set ℂ} {a b x y z w v p q : ℂ}
  {f g : ℂ → ℂ} {γ η ρ ξ τ : C(I,ℂ)} {s t : I}
  {A B E H : Set ℂ} {j l : ℂ → ℂ}

/-- An injective arc from the lower connector to the upper connector.
It meets each of them only at its designated endpoint. -/
public structure Rail (A B : Set ℂ) (γ : C(I,ℂ)) : Prop where
  inj : Injective γ
  start : γ 0 ∈ A
  finish : γ 1 ∈ B
  low : ∀ t, γ t ∈ A → t = 0
  high : ∀ t, γ t ∈ B → t = 1

/-- The two sides and their connectors. No injective parametrization of
the connectors or of the whole trace is assumed. -/
public structure RailPair (A B : Set ℂ) (γ η : C(I,ℂ)) : Prop where
  bottom : IsCompact A
  top : IsCompact B
  apart : Disjoint A B
  left : Rail A B γ
  right : Rail A B η
  separate : Disjoint (range γ) (range η)

@[expose] public def railSet (A B : Set ℂ) (γ η : C(I,ℂ)) :=
  (A ∪ B) ∪ (range γ ∪ range η)

public theorem RailPair.compact (h : RailPair A B γ η) : IsCompact (railSet A B γ η) :=
  (h.bottom.union h.top).union
    ((isCompact_range γ.continuous).union (isCompact_range η.continuous))

public theorem RailPair.off (n : a ∉ railSet A B γ η) :
    (∀ t, γ t ≠ a) ∧ ∀ t, η t ≠ a :=
  ⟨fun t e => n (.inr (.inl ⟨t,e⟩)),fun t e => n (.inr (.inr ⟨t,e⟩))⟩

/-- Transport from one specified branch on the bottom to another
on the top. Its truth value records the sign. -/
@[expose] public def positiveStep (a : ℂ) (f g : ℂ → ℂ) (γ : C(I,ℂ)) : Prop :=
  RootStep a γ (f (γ 0)) (g (γ 1))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
