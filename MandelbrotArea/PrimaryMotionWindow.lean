module

public import MandelbrotArea.PrimaryMotionConnected
public import MandelbrotArea.PrimaryLiftMove
public import MandelbrotArea.DiskSystemLegs
public import MandelbrotArea.ReturnFramePatch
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
# Finite lifetime on the whole closed parameter window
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

/-- A full separated return supplies the first push with finite
lifetime at the original parameter. -/
public theorem Full.expires (h : Full b m c ψ φ) (p : 0 < m) :
    ∃ P, Push m c (physical m c '' (φ '' disk)) P ∧ Expires m c P := by
  obtain ⟨s,l,r⟩ := exists_between b.upper
  have a : Slice b s := ⟨l,r⟩
  obtain ⟨G,d⟩ := h.base.legs
  have v : Tower b m c ψ φ s G := ⟨h,a,d⟩
  have u := v.round (Nat.zero_le m) 0
  obtain ⟨P,e,q⟩ := compact_move u.opened u.connected (v.central 0)
    (show (0:ℂ) ∈ interior (piece m c ψ φ s G 0 0) from v.marked (Nat.zero_le _) _)
  have z : Push m c (interior (piece m c ψ φ s G 0 0)) P := ⟨e,q⟩
  have sub : piece m c ψ φ s G 0 0 ⊆ physical m c '' (φ '' disk) := by
    rw [d.start (h.weak 0) a]
    exact image_mono ((h.weak 0).layer_target a 0)
  refine ⟨P,z.enlarge (interior_subset.trans sub),?_⟩
  intro γ b'
  filter_upwards [v.lifetime p b'] with n w
  intro η t
  exact w z t

/-- At every sufficiently high depth, the closed parameter window
inherits finite lifetime for all pushes in all weak physical targets.
There is no access or path-connectedness hypothesis at its boundary. -/
public theorem closed_lifetime (b : Sizes) :
    ∃ k : ℕ, ∀ {m n : ℕ} {c x : ℂ} {ψ φ : ℂ → ℂ}, 0 < m → k ≤ n →
      Full b m c ψ φ → x ∈ closure (patch b m c n) → EndsHere b m n x := by
  obtain ⟨k,w⟩ := lifetime_connected b
  obtain ⟨j,e⟩ := common_lifetime b
  refine ⟨max k j,?_⟩
  intro m n c x ψ φ p q h l
  have a : c ∈ admits b m n := ⟨ψ,φ,h.all n⟩
  have z : c ∈ closure (patch b m c n) := subset_closure (mem_connectedComponentIn a)
  have y : IsPreconnected (closure (patch b m c n)) :=
    isPreconnected_connectedComponentIn.closure
  have o := w p ((le_max_left _ _).trans q) y (fun _ u => patch_weak u) z l
  obtain ⟨P,d,t⟩ := h.expires p
  exact o.mp ((e ((le_max_right _ _).trans q) (h.weak n) d).mpr t)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
