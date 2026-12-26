module

public import MandelbrotArea.PrimaryMotionBlock
public import MandelbrotArea.PhysicalRoomAmple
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
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# A single polynomial suffices for the geometric estimate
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
  {α C : ℝ} {ε : Sizes → ℝ}

/-- A geometric estimate involving just one polynomial and its finite
disk system. The lifetime requirement is qualitative for each path.
The constants α and C must work independently of the chart bounds. -/
@[expose] public def FiniteRoom (α C : ℝ) (ε : Sizes → ℝ) (m : ℕ) : Prop :=
  ∀ ⦃b : Sizes⦄ ⦃n : ℕ⦄ ⦃x : ℂ⦄ ⦃ψ φ : ℂ → ℂ⦄ ⦃s : ℝ⦄ ⦃G : ℕ → ℂ → ℂ⦄ ⦃k : ℕ⦄
    ⦃P : ℂ ≃ₜ ℂ⦄, Block (ε b) b m n x ψ φ s G k →
    piece m x ψ φ s G 0 (k+1) ⊆ ball (0:ℂ) 5 →
    Push m x (interior (piece m x ψ φ s G 0 (k+8))) P →
    Cycles m x P → Expires m x P → HasRoom α C m x (piece m x ψ φ s G 0 (k+1))

/-- Finite geometry with no parameter family in its statement
suffices simultaneously at the original and frontier parameters. -/
public theorem improve_of_finite (α C : ℝ) (ε : Sizes → ℝ) :
    ∃ l₀ : Sizes → ℕ, ∀ ⦃m : ℕ⦄, 0 < m → FiniteRoom α C ε m →
      ∀ c : ℂ, Improve α C ε l₀ m c := by
  choose l₀ w using closed_lifetime
  refine ⟨l₀,?_⟩
  intro m p t c b n x ψ φ s G k q z i h small
  obtain ⟨χ,τ,v⟩ := z
  have mem : x ∈ closure (patch b m c n) := by
    rcases i with y|f
    · rw [y]
      exact subset_closure (mem_connectedComponentIn (show c ∈ admits b m n from
          ⟨χ,τ,v.all n⟩))
    exact frontier_subset_closure f
  obtain ⟨P,a,d,y⟩ := h.closing (w b p q v mem)
  exact t h small a d y

/-- In the primitive branch only the uniform finite geometric estimate
remains in this implication to the coverage inequality. -/
public theorem ample_of_finite (h : PrimitiveInfinite c) (p : 0 < α) (q : 0 < C)
    (u : ∀ b, 0 < ε b) (a : ∀ᶠ m : ℕ in atTop, FiniteRoom α C ε m) : Ample c := by
  obtain ⟨l₀,e⟩ := improve_of_finite α C ε
  apply primitive_ample h p q u (l₀ := l₀)
  filter_upwards [a,eventually_gt_atTop 0] with m t d
  exact fun _ => e d t c

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
