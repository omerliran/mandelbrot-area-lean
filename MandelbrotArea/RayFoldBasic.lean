module

public import MandelbrotArea.RayStripInduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Narrow a marked strip and reroute its transverse intervals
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
 {u₀ t₀ j₀ i₀ : ℕ}  {a₁ a₂ : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)} {s₁ s₂ t₁ t₂ : ℝ}
  {X Y Z : Set C(I,ℂ)} {ρ τ : C(I,ℂ)} {a' b' : ℂ}
  {α : C(ℝ,ℂ)} {D₁ D₂ : C(ℂ,ℂ)} {A₀ A₁ : I × I → ℂ} {v w : I}
  {C₀ C₁ : ℝ × ℝ → ℂ} {ε : ℝ} {B₀ B₁ : C(Icc (0:ℝ) ε, C(I,ℂ))}
  {O : Set ℂ}

/-- Variable width in the original strip coordinates. -/
public structure Taper (C₀ : ℝ × ℝ → ℂ) (L : ℝ) (O : Set ℂ) (w : ℝ → ℝ) : Prop where
  co : Continuous w
  zero : w 0 = 0
  pos : ∀ s ∈ Ioo 0 L, 0 < w s
  small : ∀ s ∈ Ioo 0 L, w s ≤ s
  tail : ∀ s ∈ Ioo 0 L, w s ≤ L-s
  start : ∀ᶠ s in 𝓝 (0:ℝ), w s = s
  inside : ∀ s ∈ Ioo 0 L, ∀ v, |v| ≤ w s → C₀ (s,v) ∈ O

/-- The closed transverse intervals include the collapsed one at zero.
The escaping end is excluded. -/
public abbrev Row (L : ℝ) := Ico (0:ℝ) L × I

@[expose] public def openRows (L : ℝ) : Set (Row L) :=
  {z | 0 < z.1.val ∧ z.2 ≠ 0 ∧ z.2 ≠ 1}

@[expose] public def rowPos (w : ℝ → ℝ) (z : Row L) : ℝ × ℝ :=
  (z.1.val, (2*z.2.val-1)*w z.1.val)

/-- The geometry required for folding the closed transverse intervals. -/
public structure Panel (M S O : Set ℂ) (L : ℝ) (R : Row L → ℂ) : Prop where
  proper : IsProperMap R
  op : IsOpen (R '' openRows L)
  inside : ∀ z, R z ∈ O
  cancel : ∀ z y, R z = R y → z = y ∨ (z.1.val = 0 ∧ y.1.val = 0)
  tip : ∀ z : Row L, z.1.val = 0 → ∀ t, R (z.1,t) = R z
  marks : ∀ z, R z ∈ M ↔ z.1.val = 0
  hits : S ⊆ range R
  middle : ∀ z, R z ∈ S ↔ 0 < z.1.val ∧ z.2.val = 1/2

/-- Replacement of each transverse interval by a path missing the
slit. The collapsed endpoint and two outer edges remain fixed. -/
public structure Reroute (M S O : Set ℂ) (L : ℝ) (R A : Row L → ℂ) : Prop where
  co : Continuous A
  inside : ∀ z, A z ∈ O
  fixed : ∀ z, z ∉ openRows L → A z = R z
  free : ∀ z, 0 < z.1.val → A z ∉ M ∧ A z ∉ S

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
