module

public import MandelbrotArea.PrimaryMotionTransport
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
# Finite lifetime on a connected set of parameters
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

/-- Uniformity over frames and pushes at a single parameter, with
the threshold still allowed to depend on the marked path and push. -/
@[expose] public def EndsHere (b : Sizes) (m n : ℕ) (x : ℂ) : Prop :=
  ∀ ⦃ψ φ : ℂ → ℂ⦄, Weak b m n x ψ φ →
    ∀ ⦃P : ℂ ≃ₜ ℂ⦄, Push m x (physical m x '' (φ '' disk)) P → Expires m x P

/-- At any fixed large enough depth, a witness for one chosen push
suffices for every weak frame and push. -/
public theorem common_lifetime (b : Sizes) :
    ∃ k, ∀ {m n : ℕ}, k ≤ n → ∀ {x : ℂ} {ψ φ : ℂ → ℂ} {P : ℂ ≃ₜ ℂ},
      Weak b m n x ψ φ → Push m x (physical m x '' (φ '' disk)) P →
        (EndsHere b m n x ↔ Expires m x P) := by
  obtain ⟨k,_,o⟩ := central_overlap b
  refine ⟨k,?_⟩
  intro m n q x ψ φ P h a
  refine ⟨fun v => v h a,?_⟩
  intro v g f w Q d
  obtain ⟨F,e,j⟩ := h.common_push w (o q h w)
  exact (w.pocket.expires_iff j d).mp ((h.pocket.expires_iff a e).mp v)

/-- No accessibility of the boundary is needed. The relative
neighborhood on which lifetime is unchanged may depend on the point. -/
public theorem lifetime_connected (b : Sizes) :
    ∃ k, ∀ {m n : ℕ}, 0 < m → k ≤ n → ∀ {S : Set ℂ}, IsPreconnected S →
      (∀ x ∈ S, ∃ ψ φ, Weak b m n x ψ φ) →
      ∀ ⦃x y : ℂ⦄, x ∈ S → y ∈ S → (EndsHere b m n x ↔ EndsHere b m n y) := by
  obtain ⟨k,e⟩ := common_lifetime b
  refine ⟨k,?_⟩
  intro m n p q S c h x y a d
  choose! A T t using h
  let f := EndsHere b m n
  refine c.induction₂' (fun x y => f x ↔ f y) ?_
    (fun _ _ _ _ _ _ u v => u.trans v) a d
  intro z _
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  have l := hu.trans nhdsWithin_le_nhds
  have v : ∀ᶠ y in (u : Filter ℂ), Weak b m n y (A y) (T y) :=
    (eventually_mem_set.mpr (hu self_mem_nhdsWithin)).mono t
  obtain ⟨ψ,φ,w,r⟩ := limit_transport u l p v
  filter_upwards [r,v] with y i j
  obtain ⟨P,Q,g,b',o⟩ := i
  have eq := (e q w g).trans (o.trans (e q j b').symm)
  exact ⟨eq,eq.symm⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
