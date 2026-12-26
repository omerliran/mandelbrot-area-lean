module

public import MandelbrotArea.CommonReturnBasic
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
# Passing through a common finite iterate up to its first exit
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

public lemma Along.agree (l : Along u R f E) (s : Along u R g U) : EqOn f g (E ∩ U) :=
  fun _ h => tendsto_nhds_unique (l h.1 tendsto_const_nhds) (s h.2 tendsto_const_nhds)

/-- The value at the first exit is included, even when convergence
of the next step on the frontier would be unwarranted. -/
public lemma Along.iterate (l : Along u R f E) (n : ℕ)
    (h : ∀ j < n, f^[j] x ∈ E) (t : Tendsto X (u : Filter ι) (𝓝 x)) :
    Tendsto (fun i => (R i)^[n] (X i)) (u : Filter ι) (𝓝 (f^[n] x)) := by
  induction n with
  | zero => exact t
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact l (h _ (lt_add_one _)) (ih fun j p => h j (by omega))

/-- For every fixed number of steps, images of the whole limiting
filled set lie in any prescribed open neighborhood of it eventually. -/
public theorem Along.filled_image (l : Along u R f E) (a : Model f E V)
    (o : IsOpen W) (k : filled f E ⊆ W) (n : ℕ) :
    ∀ᶠ i in (u : Filter ι), MapsTo ((R i)^[n]) (filled f E) W := by
  by_contra bad
  let Y := fun i => Classical.epsilon fun z => z ∈ filled f E ∧ (R i)^[n] z ∉ W
  have y : ∀ᶠ i in (u : Filter ι), Y i ∈ filled f E ∧ (R i)^[n] (Y i) ∉ W := by
    filter_upwards [Ultrafilter.eventually_not.mpr bad] with i h
    apply Classical.epsilon_spec (p := fun z => z ∈ filled f E ∧ (R i)^[n] z ∉ W)
    exact not_subset.mp (show ¬ filled f E ⊆ (R i)^[n] ⁻¹' W from h)
  have b : filled f E ∈ u.map Y := Ultrafilter.mem_map.mpr (y.mono fun _ v => v.1)
  obtain ⟨x,p,r⟩ := a.compact.ultrafilter_le_nhds' _ b
  rw [Ultrafilter.coe_map] at r
  have t : Tendsto Y (u : Filter ι) (𝓝 x) := r
  have m := (l.iterate n (fun j _ => p j) t).eventually (o.eventually_mem (k (a.forward.iterate n p)))
  obtain ⟨i,⟨_,h⟩,v⟩ := (y.and m).exists
  exact h v

public lemma Along.upper (l : Along u R f E) (a : Model f E V)
    (h : Continuous g) (d : ∀ z ∈ filled f E, ‖g z‖ < L) (n : ℕ) :
    ∀ᶠ i in (u : Filter ι), ∀ z ∈ filled f E, ‖g ((R i)^[n] z)‖ ≤ L := by
  have k : filled f E ⊆ {z | ‖g z‖ < L} := fun _ w => d _ w
  exact (l.filled_image a (isOpen_lt h.norm continuous_const) k n).mono
    (fun _ p _ s => le_of_lt (p s))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
