module

public import MandelbrotArea.CommonReturnCenter
public import MandelbrotArea.CommonReturnTrailGlue
public import MandelbrotArea.CommonReturnTrailMove
public import MandelbrotArea.CommonReturnTrailDisk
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
# Canonical transport from the returning value to zero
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

public theorem central_existence (p : 1 < n) (h : ∃ ψ φ, Weak b m n x ψ φ) :
    ∃ γ ∈ centralChoices b m n x, critical m x = 0 → γ = 0 := by
  obtain ⟨ψ,φ,t⟩ := h
  obtain ⟨γ,k,z⟩ := t.round.path (t.value_mem p) t.return_map.critical_mem
  exact ⟨γ,⟨ψ,φ,t,k⟩,fun e => z e rfl⟩

public theorem central_persists (p : 1 < n)
    (h : ∀ x ∈ S, ∃ ψ φ, Weak b m n x ψ φ) :
    Persists S (critical m) (fun _ => 0) (centralChoices b m n) := by
  intro x _ u hs l
  choose! P Q e using h
  have t : ∀ᶠ y in (u : Filter ℂ), y ∈ S := hs
  have v := t.mono fun y hy => e y hy
  obtain ⟨ψ,φ,w,c,_⟩ := weak_limit u (X := id) (tendsto_id.mono_right l) v
  obtain ⟨γ,k,_⟩ := w.round.path (w.value_mem p) w.return_map.critical_mem
  have moving := physical_move u l w.base.ne w.base.source
    (v.mono fun _ q => q.base.source) c k
  refine ⟨γ,⟨ψ,φ,w,k⟩,?_⟩
  filter_upwards [v,moving] with y y₁ y₂
  exact ⟨P y,Q y,y₁,y₂⟩

/-- The central path hypothesis in the root count is automatic after
one fixed depth, on every parameter set carrying weak witnesses. -/
public theorem automatic_carry (b : Sizes) :
    ∃ k : ℕ, 1 < k ∧ ∀ {m n : ℕ} {S : Set ℂ}, k ≤ n →
      (∀ x ∈ S, ∃ ψ φ, Weak b m n x ψ φ) → Carry m S := by
  obtain ⟨k,p,o⟩ := central_overlap b
  refine ⟨k,p,?_⟩
  intro m n S q h
  have r := p.trans_le q
  have a (x) (_ : x ∈ S) : ∀ γ ∈ centralChoices b m n x, ∀ η ∈ centralChoices b m n x,
      JoinedIn (trails (critical m x) 0 (avoid m critical x)) γ η := by
    rintro γ ⟨ψ,φ,v,t⟩ η ⟨g,f,j,s⟩
    exact v.round.bridge j.round v.no_intermediate j.no_intermediate (o q v j) t s
  choose! γ g z using fun x (e : x ∈ S) => central_existence r (h x e)
  refine ⟨γ,?_,z,?_⟩
  · intro x e
    rw [central_trails]
    exact (a x e _ (g x e) _ (g x e)).source_mem
  intro x e
  obtain ⟨U,l,j,θ,t,v⟩ := (central_persists r h).local_paths (critical_entire m).continuous
    continuous_const (fun i _ => (critical_entire i).continuous) a e (g x e)
  refine ⟨U,l,j,θ,t,?_⟩
  intro y w
  rw [central_trails]
  exact v y w _ (g y (j w))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
