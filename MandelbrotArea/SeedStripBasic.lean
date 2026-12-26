module

public import MandelbrotArea.RayFoldRibbon

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# A straight segment to the pole in inverted coordinates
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
  {a₀ : ℝ} {T₀ : ℂ ≃ₜ ℂ}

/-- Inverted coordinates based at a remote real point. The value
at the pole uses total inversion and carries no continuity assertion. -/
@[expose] public def invertAt (a₀ : ℝ) (z : ℂ) : ℂ := (z - (a₀:ℂ))⁻¹

@[expose] public def undoAt (a₀ : ℝ) (w : ℂ) : ℂ := (a₀:ℂ) + w⁻¹

/-- Place the origin at the mark and the point L at the pole of
the inverse transformation. -/
@[expose] public def seedMap (a₀ : ℝ) (T₀ : ℂ ≃ₜ ℂ) (z : ℝ × ℝ) : ℂ :=
  undoAt a₀ (T₀ ((z.1:ℂ) + z.2 * Complex.I))

/-- A time change with a prescribed tail. -/
@[expose] public def seedTime (a₀ L t : ℝ) : ℝ :=
  L - (max (a₀ + t) (L⁻¹ + t/2))⁻¹

@[expose] public def seedLine (a₀ L : ℝ) (T₀ : ℂ ≃ₜ ℂ) (t : ℝ) : ℂ :=
  seedMap a₀ T₀ (seedTime a₀ L (max t 0),0)

/-- Requirements on a plane homeomorphism in inverted coordinates.
The horizontal segment alone has to miss the compact diagram K.
The rest of the small square need only miss the other marks. -/
public structure Positioned (M K : Set ℂ) (a₀ L : ℝ) (T₀ : ℂ ≃ₜ ℂ) : Prop where
  pos : 0 < L
  far : a₀ < L⁻¹
  tip : undoAt a₀ (T₀ 0) ∈ M
  pole : T₀ L = 0
  germ : ∀ᶠ z in 𝓝 (L:ℂ), T₀ z = z - (L:ℂ)
  avoid : ∀ s ∈ Ioo 0 L, seedMap a₀ T₀ (s,0) ∉ K
  clear : ∀ z : ℝ × ℝ, z ≠ (0,0) → |z.1| < L → |z.2| < L → seedMap a₀ T₀ z ∉ M

public theorem invert_undo (a₀ : ℝ) (z : ℂ) : invertAt a₀ (undoAt a₀ z) = z := by
  simp [invertAt,undoAt]

public theorem undo_invert (a₀ : ℝ) (z : ℂ) : undoAt a₀ (invertAt a₀ z) = z := by
  simp [invertAt,undoAt]

public theorem seed_inj (a₀ : ℝ) (T₀ : ℂ ≃ₜ ℂ) : Injective (seedMap a₀ T₀) := by
  intro x y h
  have e := congrArg (invertAt a₀) h
  simp only [seedMap,invert_undo,T₀.injective.eq_iff] at e
  exact Prod.ext (by simpa using congrArg Complex.re e) (by simpa using congrArg Complex.im e)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
