module

public import MandelbrotArea.PrimaryMotionPlaces
public import MandelbrotArea.PrimaryMotionLift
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
# Transporting chains and finite lifetime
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
  {α : I → ℂ} {R B : I → ℂ ≃ₜ ℂ}

public theorem Track.primary (h : Track m α B R) (p : 0 < m)
    (v : Primary m (α 0) (R 0) γ η) :
    Primary m (α 1) (R 1) (moved (B 1) γ) (moved (B 1) η) := by
  have g := h.places 1
  obtain ⟨ρ,e,d⟩ := v.lift
  obtain ⟨ξ,z,q⟩ := h.lift p (e.symm.horizontal v.finish) (d.symm.horizontal v.start)
  refine ⟨g.horizontal v.start,g.horizontal v.finish,ξ,z.symm.trans (g.same e),?_⟩
  rw [q]
  exact g.same d

public theorem Track.pulls (h : Track m α B R) (p : 0 < m)
    (v : Pulls m (α 0) (R 0) γ n η) :
    Pulls m (α 1) (R 1) (moved (B 1) γ) n (moved (B 1) η) := by
  induction v with
  | zero => exact .zero
  | step _ k ih => exact .step ih (h.primary p k)

public theorem Track.backward (h : Track m α B R) (p : 0 < m)
    (v : Expires m (α 1) (R 1)) : Expires m (α 0) (R 0) := by
  intro γ u
  filter_upwards [v ((h.places 1).horizontal u)] with n e
  intro η y
  have k := (h.places 1).symm.peripheral (e (h.pulls p y))
  have l : moved (B 1).symm (moved (B 1) η) = η :=
    ContinuousMap.ext (fun _ => (B 1).symm_apply_apply _)
  rwa [l] at k

/-- Finite lifetime is unchanged by moving labels and pushes along a track. -/
public theorem Track.expires_iff (h : Track m α B R) (p : 0 < m) :
    Expires m (α 0) (R 0) ↔ Expires m (α 1) (R 1) := by
  refine ⟨?_,h.backward p⟩
  simpa only [unitInterval.symm_zero,unitInterval.symm_one] using h.reverse.backward p

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
