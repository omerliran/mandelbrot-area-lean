module

public import MandelbrotArea.PhysicalRoomSizes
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
# The same physical estimate at the base and at each frontier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {d₀ α C R a₀ : ℝ}
  {ε : Sizes → ℝ} {l₀ : Sizes → ℕ}

/-- The remaining geometric estimate is on actual finite disks. It
is needed at the original full return and on its window frontiers.
The accuracy and the minimum tested depth may depend on the initial
weak constants. The two physical ratios must be independent of them. -/
@[expose] public def Improve (α C : ℝ) (ε : Sizes → ℝ) (l₀ : Sizes → ℕ)
    (m : ℕ) (c : ℂ) : Prop :=
  ∀ {b : Sizes} {n : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ} {k : ℕ},
    l₀ b ≤ n → (∃ χ τ, Full b m c χ τ) →
    (x = c ∨ x ∈ frontier (patch b m c n)) → Block (ε b) b m n x ψ φ s G k →
    piece m x ψ φ s G 0 (k+1) ⊆ ball (0:ℂ) 5 →
    HasRoom α C m x (piece m x ψ φ s G 0 (k+1))

/-- First apply the geometric estimate at the original parameter.
Even the least required depth can depend on the original bounds,
since this frame carries the entire marked orbit. -/
public theorem Improve.initial (t : Improve α C ε l₀ m c) (p : ∀ b, 0 < ε b)
    (h : Primitive c (m+1) U V) :
    ∃ K, HasRoom α C m c K ∧ ‖c‖ < 4 ∧ K ⊆ ball (0:ℂ) 5 ∧
      (quad c)^[m+1] 0 ∈ K ∧ ∀ j, (quad c)^[m+1]^[j] 0 ∈ K := by
  obtain ⟨b,n,ψ,φ,s,G,k,v,a,_,q,g⟩ := primitive_block h ε p
  have e : Block (ε b) b m (n+l₀ b) c ψ φ s G k :=
    ⟨v.weak _,a.slice,a.legs,a.pos,a.depth.trans (Nat.le_add_right _ _),a.near⟩
  exact ⟨_,t (Nat.le_add_left _ _) ⟨ψ,φ,v⟩ (.inl rfl) e q,
    (v.all 0).param,q,a.value,g⟩

/-- At a frontier parameter carrying the extra itinerary, improvement
keeps the required orbit regardless of the chosen block. -/
public theorem frontier_room (b : Sizes) (p : ∀ b, 0 < ε b) (α C : ℝ) (l₀ : Sizes → ℕ) :
    ∃ J : ℕ, ∀ᶠ m : ℕ in atTop, ∀ {c : ℂ} {n : ℕ},
      Improve α C ε l₀ m c → (∃ χ τ, Full b m c χ τ) → l₀ b + J + 20 ≤ n →
      ∀ x ∈ frontier (patch b m c n), ∀ ψ φ, Weak b m n x ψ φ →
        (∀ j ≤ n+J, (mark m j).eval x ∈ ψ '' disk) →
        ∃ K, HasRoom α C m x K ∧ ‖x‖ < 4 ∧ K ⊆ ball (0:ℂ) 5 ∧
          (quad x)^[m+1] 0 ∈ K ∧ ∀ j ≤ n, (quad x)^[m+1]^[j] 0 ∈ K := by
  obtain ⟨J,f⟩ := extension_block b _ (p b)
  refine ⟨J,?_⟩
  filter_upwards [f] with m y
  intro c n t a l x r ψ φ h s
  obtain ⟨w,_,_,_,v,q,g⟩ := y (by omega : J+20 ≤ n) h s
  exact ⟨_,t (by omega) a (.inr r) v q,w,q,v.value,g⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
