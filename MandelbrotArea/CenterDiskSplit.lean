module

public import MandelbrotArea.PrincipalSurgeryEscape
public import MandelbrotArea.LocalZero
public import MandelbrotArea.PrecriticalMotion
public import MandelbrotArea.SolidRoots
public import MandelbrotArea.HolomorphicMotion
public import MandelbrotArea.CriticalPassage
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The escaping critical value separates opposite inverse sheets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Trail
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {J L : ℂ → Set ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
/-- A quadratic is injective on every connected subset of its
bounded-orbit set when the critical point escapes. -/
public theorem separated (k : IsCompact (boundedSet w)) (t : w ∉ M)
    (p : IsPreconnected S) (u : S ⊆ boundedSet w) : InjOn (quad w) S := by
  have a : w ∉ boundedSet w := by
    rintro ⟨B,g⟩
    apply t
    refine ⟨max 0 B,fun i ↦ ?_⟩
    cases i with
    | zero => exact (show ‖(0:ℂ)‖ ≤ 0 by simp).trans (le_max_left _ _)
    | succ n =>
      change ‖(quad w)^[n+1] 0‖ ≤ _
      rw [iterate_succ_apply,show quad w 0 = w by simp [quad]]
      exact (g n).trans (le_max_right _ _)
  have h : solid (boundedSet w) ⊆ boundedSet w := by
    obtain ⟨B,b⟩ := k.isBounded.exists_norm_le
    intro z v
    refine ⟨|B|,fun i ↦ v _ (Envelope.entire w i) _ (abs_nonneg B) (fun x m ↦ ?_)⟩
    apply (le_trans _ (le_abs_self B))
    apply b
    obtain ⟨D,d⟩ := m
    exact ⟨D,fun j ↦ by rw [← iterate_add_apply]; exact d _⟩
  obtain ⟨g,d,v⟩ := Envelope.root (f:=fun z ↦ z-w) k h (continuous_id.sub continuous_const)
    ((finite_singleton w).subset (fun _ h ↦ sub_eq_zero.mp h)) (fun _ b ↦ sub_ne_zero.mpr (fun r ↦ a (r ▸ b)))
  have n (z) (m : z ∈ S) : z ≠ 0 := by
    intro e
    have i := Gluing.forward (u m)
    rw [e,show quad w 0 = w by simp [quad]] at i
    exact a i
  let Y := fun z ↦ g (quad w z)
  have r : Continuous Y := d.comp (Envelope.entire w 1).continuous
  have j (z) (m : z ∈ S) : Y z = z ∨ Y z = -z := by
    have l := v _ (Gluing.forward (u m))
    rw [quad,add_sub_cancel_right] at l
    exact eq_or_eq_neg_of_sq_eq_sq _ _ l
  let D := {z : ℂ | Y z = z}
  let E := {z : ℂ | Y z = -z}
  have D₀ : IsClosed D := isClosed_eq r continuous_id
  have E₀ : IsClosed E := isClosed_eq r continuous_id.neg
  have c : S ⊆ D ∨ S ⊆ E := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp p _ _ D₀ E₀ (fun z m ↦ j z m)
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨m,h₁,h₂⟩
    have f : Y z = z := h₁
    have g₀ : Y z = -z := h₂
    exact n _ m (by linear_combination (g₀-f)/2)
  intro x i y l e
  have m : Y x = Y y := congrArg g e
  rcases c with c|c
  · exact (show Y x = x from c i).symm.trans (m.trans (c l))
  exact neg_injective ((show Y x = -x from c i).symm.trans (m.trans (c l)))

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
