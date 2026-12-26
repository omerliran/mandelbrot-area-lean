module

public import MandelbrotArea.FollowTipMain
public import MandelbrotArea.MarkedJoinSize
public import MandelbrotArea.MarkedJoinFiber
public import MandelbrotArea.FiniteExteriorLabels
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Terminal values of a lift from a specified initial point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {n l u : ℕ} {A : Set ℂ}

/-- Possible terminal points of exact lifts of a fixed path starting
at a specified point. -/
@[expose] public def tipValues (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) (a : ℂ) (γ : C(I,ℂ)) : Set ℂ :=
  {z | ∃ τ : C(I,ℂ), τ 0 = a ∧ τ 1 = z ∧ (projectPath x P)^[j] τ = γ}

/-- Count the visits to the critical point strictly before applying
the last iterate. The initial time is included. -/
@[expose] public def criticalTimes (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) (a : ℂ) : Finset ℕ :=
  (Finset.range j).filter (fun k => (P ∘ quad x)^[k] a = 0)

public theorem mem_criticalTimes : l ∈ criticalTimes x P j a ↔
    l < j ∧ (P ∘ quad x)^[l] a = 0 := by
  simp [criticalTimes]

public theorem tipValues_off (e : z ∈ tipValues x P j a γ) :
    (P ∘ quad x)^[j] z = γ 1 := by
  obtain ⟨τ,_,rfl,rfl⟩ := e
  exact (project_iterate x P j τ 1).symm

public theorem tipValues_finite (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) (a : ℂ) (γ : C(I,ℂ)) :
    (tipValues x P j a γ).Finite :=
  (pushed_finite x P j (γ 1)).subset (fun _ h => tipValues_off h)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
