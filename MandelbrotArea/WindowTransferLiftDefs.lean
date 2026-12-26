module

public import MandelbrotArea.WindowTransferBasic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.CompactOpen

/-!
# Central paths in a finite window

A continuous curve in the space of admissible paths is precisely an
endpoint-fixed homotopy in the complement of the intermediate marks.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

@[expose] public def centralPaths (m : ℕ) (x : ℂ) : Set C(I,ℂ) :=
  {γ | γ 0 = critical m x ∧ γ 1 = 0 ∧ ∀ i < m, ∀ t, γ t ≠ critical i x}

/-- A class of paths back to zero with local continuous representatives.
At each center choose the constant representative. The reference paths
themselves need not depend continuously on the parameter. -/
@[expose] public def Carry (m : ℕ) (D : Set ℂ) : Prop :=
  ∃ γ : ℂ → C(I,ℂ), (∀ x ∈ D, γ x ∈ centralPaths m x) ∧
    (∀ x ∈ D, critical m x = 0 → γ x = 0) ∧
    ∀ x ∈ D, ∃ U ∈ 𝓝[D] x, U ⊆ D ∧ ∃ θ : ℂ → C(I,ℂ), ContinuousOn θ U ∧
      ∀ y ∈ U, JoinedIn (centralPaths m y) (γ y) (θ y)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
