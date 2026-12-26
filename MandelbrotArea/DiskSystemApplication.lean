module

public import MandelbrotArea.DiskSystemBlock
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
# Building the finite disk system in both coverage tests
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- Starting from a primitive restriction, obtain actual disks with
any required relative error simultaneously over the entire cycle.
The function setting the error may depend on the initial chart bounds. -/
public theorem primitive_block (h : Primitive c (m+1) U V)
    (ε : Sizes → ℝ) (pos : ∀ b, 0 < ε b) :
    ∃ b n ψ φ s G k, Full b m c ψ φ ∧ Block (ε b) b m n c ψ φ s G k ∧
      filled ((quad c)^[m+1]) (physical m c '' (ψ '' disk)) =
        filled ((quad c)^[m+1]) U ∧
      piece m c ψ φ s G 0 (k+1) ⊆ ball (0:ℂ) 5 ∧
      ∀ j, (quad c)^[m+1]^[j] 0 ∈ piece m c ψ φ s G 0 (k+1) := by
  obtain ⟨b,ψ,φ,v,eq,t⟩ := primitive_full h
  obtain ⟨J,g⟩ := select_block b _ (pos b)
  obtain ⟨s,G,k,a,_⟩ := g (v.weak (J+20)) le_rfl
  refine ⟨b,_,ψ,φ,s,G,k,v,a,eq,a.bound ?_,fun j => a.central fun i _ => v.visits i⟩
  exact subset_closure.trans (a.frame.return_map.inside.trans (subset_closure.trans t))

/-- At all sufficiently large periods, surviving a fixed number of
extra steps puts the whole original itinerary in a single physical
piece. Both thresholds are uniform in the parameter and the frame. -/
public theorem extension_block (b : Sizes) (r : ℝ) (u : 0 < r) :
    ∃ J : ℕ, ∀ᶠ m : ℕ in atTop, ∀ {n : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ},
      J+20 ≤ n → Weak b m n x ψ φ →
      (∀ j ≤ n+J, (mark m j).eval x ∈ ψ '' disk) →
      ‖x‖ < 4 ∧ ∃ s G k, Block r b m n x ψ φ s G k ∧
        piece m x ψ φ s G 0 (k+1) ⊆ ball (0:ℂ) 5 ∧
        ∀ j ≤ n, (quad x)^[m+1]^[j] 0 ∈ piece m x ψ φ s G 0 (k+1) := by
  obtain ⟨J,g⟩ := select_block b r u
  refine ⟨J,?_⟩
  filter_upwards [physical_escape b] with m e
  intro n x ψ φ j h t
  obtain ⟨s,G,k,a,l⟩ := g h j
  exact ⟨(e h).1,s,G,k,a,a.bound (e h).2,fun i u => a.central (fun j p => t _ (by omega))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
