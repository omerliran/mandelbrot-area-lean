module

public import MandelbrotArea.PrimaryMotionWindow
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
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# A single push in the smallest central disk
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

public theorem Block.push (h : Block r b m n x ψ φ s G k) :
    ∃ P, Push m x (interior (piece m x ψ φ s G 0 (k+8))) P := by
  let L := Homeomorph.mulRight₀ _ (inv_ne_zero h.frame.base.ne)
  have eq : physical m x = (L : ℂ → ℂ) := funext fun _ => div_eq_mul_inv _ _
  have c : IsPreconnected (interior (piece m x ψ φ s G 0 (k+8))) := by
    rw [h.legs.start h.frame h.slice,eq,← L.image_interior]
    exact (h.frame.layer_round h.slice
      (j := k+8) (by have := h.depth; omega)).connected.image _ L.continuous.continuousOn
  have a := h.critical (j := m+1) (by omega)
  rw [Nat.mod_self] at a
  have e : (0:ℂ) ∈ interior (piece m x ψ φ s G 0 (k+8)) := by
    simpa using h.critical (j := 0) (Nat.zero_le _)
  obtain ⟨P,d,q⟩ := compact_move isOpen_interior c a e
  exact ⟨P,d,q⟩

/-- The same push supported on the smallest central disk gives the
ordered cyclic dynamics and finite lifetime. -/
public theorem Block.closing (h : Block r b m n x ψ φ s G k) (v : EndsHere b m n x) :
    ∃ P, Push m x (interior (piece m x ψ φ s G 0 (k+8))) P ∧
      Cycles m x P ∧ Expires m x P := by
  obtain ⟨P,a⟩ := h.push
  have sub : piece m x ψ φ s G 0 (k+8) ⊆ physical m x '' (φ '' disk) := by
    rw [h.legs.start h.frame h.slice]
    exact image_mono (h.frame.layer_target h.slice _)
  have t := a.enlarge (interior_subset.trans sub)
  obtain ⟨K,_,e,l⟩ := t.support
  refine ⟨P,a,?_,v h.frame t⟩
  exact cycle_of_support h.frame.distinct_labels t.value l
    (fun i p q y => h.frame.pocket.avoids i p q (e y))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
