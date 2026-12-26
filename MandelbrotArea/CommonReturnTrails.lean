module

public import MandelbrotArea.CommonReturnDepth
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
# Paths and moving endpoints in normalized and physical disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k N : ℕ} {D E V U W K H A B S T : Set ℂ} {x y z a c : ℂ} {L δ r : ℝ}
  {ψ φ g f : ℂ → ℂ} {b : Sizes} {ι : Type*} {u : Ultrafilter ι}
  {P Q R : ι → ℂ → ℂ} {X : ι → ℂ} {M J : ι → ℕ}

/-- Continuous paths from a to c with image in the prescribed set. -/
@[expose] public def trails (a c : ℂ) (D : Set ℂ) : Set C(I,ℂ) :=
  {γ | γ 0 = a ∧ γ 1 = c ∧ ∀ t, γ t ∈ D}

/-- Holomorphic images of the open disk, with arbitrary center. -/
@[expose] public def Round (D : Set ℂ) : Prop := ∃ f : ℂ → ℂ, DiskMap f D

public lemma trails_mono {a c : ℂ} (s : D ⊆ E) :
    trails a c D ⊆ trails a c E := fun _ p => ⟨p.1,p.2.1,fun t => s (p.2.2 t)⟩

public lemma Round.opened (h : Round D) : IsOpen D := by
  obtain ⟨ψ,r⟩ := h
  rw [← r.bij.image_eq]
  exact r.openImage _ isOpen_ball Subset.rfl

public lemma Round.connected (h : Round D) : IsPreconnected D := by
  obtain ⟨ψ,r⟩ := h
  rw [← r.bij.image_eq]
  exact (convex_ball _ _).isPreconnected.image ψ r.analytic.continuousOn

/-- Adjust both endpoints by linear interpolation of their displacements. -/
@[expose] public def shiftPath (a c : ℂ → ℂ) (x y : ℂ) (γ : C(I,ℂ)) : C(I,ℂ) :=
  ⟨fun t => γ t + (1 - (t.val : ℂ)) * (a y - a x) + (t.val : ℂ) * (c y - c x),
    by fun_prop⟩

/-- A finite family of moving punctures. -/
@[expose] public def avoid (m : ℕ) (p : ℕ → ℂ → ℂ) (x : ℂ) : Set ℂ :=
  {z | ∀ i < m, z ≠ p i x}

/-- A choice of representatives which can be transported locally
along any given converging ultrafilter of allowed parameters. -/
@[expose] public def Persists (S : Set ℂ) (a c : ℂ → ℂ) (G : ℂ → Set C(I,ℂ)) : Prop :=
  ∀ x ∈ S, ∀ u : Ultrafilter ℂ, S ∈ u → (u : Filter ℂ) ≤ 𝓝 x →
    ∃ γ ∈ G x, ∀ᶠ y in (u : Filter ℂ), shiftPath a c x y γ ∈ G y

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
