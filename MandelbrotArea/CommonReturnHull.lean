module

public import MandelbrotArea.CommonReturnIterate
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
# Propagation of entire test bounds on the union of two limiting filled sets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U W K H A B S T : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ} {b : Sizes} {ι : Type*} {u : Ultrafilter ι}
  {P Q R : ι → ℂ → ℂ} {X : ι → ℂ} {M J : ι → ℕ}

open Envelope

/-- A limit of a fixed length orbit from the hull stays in that hull
as long as it is approached by the same entire iterates on both sets. -/
public theorem Along.hull_image (l : Along u R f E) (t : Along u R g U)
    (a : Model f E V) (b : Model g U W) (d : ∀ i, Differentiable ℂ (R i))
    (z : x ∈ solid (filled f E ∪ filled g U))
    (v : ∀ j < n, f^[j] x ∈ E) :
    f^[n] x ∈ solid (filled f E ∪ filled g U) := by
  intro F k L p h
  apply le_of_forall_pos_lt_add
  intro ε ep
  have r : L < L + ε/2 := lt_add_of_pos_right _ (by positivity)
  have h₁ := l.upper a k.continuous (fun w q => (h w (Or.inl q)).trans_lt r) n
  have h₂ := t.upper b k.continuous (fun w q => (h w (Or.inr q)).trans_lt r) n
  have s := l.iterate n v (tendsto_const_nhds (x := x))
  refine lt_of_le_of_lt (b := L + ε/2) ?_ (by linarith)
  apply le_of_tendsto ((k.continuous.continuousAt.tendsto.comp s).norm)
  filter_upwards [h₁,h₂] with i w q
  exact z _ (k.comp ((d i).iterate n)) _ (p.trans r.le)
    (fun y m => m.elim (w y) (q y))

public lemma Model.hull_inside (a : Model f E V) : solid (filled f E) ⊆ E := by
  obtain ⟨ψ,_,s,_⟩ := a.quad.degree_two
  exact small_disk s a.compact ⟨0,a.critical⟩ a.inside

public lemma Model.exit (_a : Model f E V) (p : x ∉ filled f E) :
    ∃ n, f^[n] x ∉ E ∧ ∀ j < n, f^[j] x ∈ E := by
  have t : ∃ n : ℕ, f^[n] x ∉ E := not_forall.mp p
  exact ⟨Nat.find t,Nat.find_spec t,fun _ l => not_not.mp (Nat.find_min t l)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
