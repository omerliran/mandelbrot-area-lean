module

public import MandelbrotArea.PrimaryLiftChain
public import MandelbrotArea.PrimaryLiftConfined
public import MandelbrotArea.PrimaryLiftPrepare
public import MandelbrotArea.DiskSystemNest
public import MandelbrotArea.DiskSystemCompact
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
# Confinement of a whole marked path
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


private theorem disk_label (h : Tower b m c ψ φ s G) (p : i ≤ m) (q : l ≤ m)
    (e : x ∈ piece m c ψ φ s G i 0) (f : x ∈ piece m c ψ φ s G l j) : i = l := by
  rcases lt_trichotomy i l with t|t|t
  · exact (disjoint_left.mp (h.legs.piece_disjoint h.full.base t q s 0 j) e f).elim
  · exact t
  exact (disjoint_left.mp (h.legs.piece_disjoint h.full.base t p s j 0) f e).elim

/-- Confinement of the clipped path and a single turn at each end
put the entire path inside the same initial disk. -/
public theorem Tower.whole (h : Tower b m c ψ φ s G)
    (r : t ≤ u) (v : Horizontal (labels m c) η)
    (e : Tails m c ψ φ s G η t u (fun i => turns m i n))
    (q : ∀ i, 1 ≤ turns m i n)
    (d : ∀ i ≤ m, η t ∈ piece m c ψ φ s G i (turns m i n) →
      ∀ w, η (clip t u w) ∈ interior (piece m c ψ φ s G i 0)) :
    ∃ i ≤ m, ∀ w, η w ∈ interior (piece m c ψ φ s G i 0) := by
  obtain ⟨i,a,y⟩ := v.1
  obtain ⟨l,b',z⟩ := v.2.1
  have left := e.left i a y.symm
  have right := e.right l b' z.symm
  have hit := d i a (left le_rfl)
  have endpt := hit 1
  rw [clip_one r] at endpt
  have eq := disk_label h a b' (interior_subset endpt) (right le_rfl)
  subst l
  have sub : piece m c ψ φ s G i (turns m i n) ⊆ interior (piece m c ψ φ s G i 0) :=
    ((h.full.weak 0).piece_anti h.slice G i (q i)).trans
      (h.legs.piece_next (h.full.weak 0) h.slice a 0)
  refine ⟨i,a,fun w => ?_⟩
  rcases le_total w t with g|g
  · exact sub (left g)
  rcases le_total u w with j|j
  · exact sub (right j)
  simpa only [clip_eq g j] using hit w

/-- There is a finite lifetime bound for all lifts of a fixed
marked path, uniform over the choice of branches and representatives. -/
public theorem Tower.enclosed (h : Tower b m c ψ φ s G) (p : 0 < m)
    (v : Horizontal (labels m c) γ) :
    ∀ᶠ n in atTop, ∀ {P : ℂ ≃ₜ ℂ} {η : C(I,ℂ)},
      Push m c (interior (piece m c ψ φ s G 0 0)) P →
      Pulls m c P γ n η →
      ∃ ξ, Same (labels m c) η ξ ∧ ∃ i ≤ m,
        ∀ w, ξ w ∈ interior (piece m c ψ φ s G i 0) := by
  obtain ⟨γ₀,t,u,o,r⟩ := h.ready v
  obtain ⟨k,g,l⟩ := ((h.confined p r.middle).and (eventually_ge_atTop 1)).exists
  filter_upwards [eventually_ge_atTop (k*(m+1))] with n y
  intro P η a w
  obtain ⟨ξ,z,e,f⟩ := h.represent_chain p a w o r
  refine ⟨ξ,z,h.whole r.order (z.horizontal (w.horizontal v)) e
    (fun i => l.trans (turns_lower y i)) ?_⟩
  intro i b' j
  apply g i b' f
  rw [ContinuousMap.comp_apply,clip_zero]
  exact (h.full.weak 0).piece_anti h.slice G i (turns_lower y i) j

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
