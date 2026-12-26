module

public import MandelbrotArea.PrimaryLiftClip
public import MandelbrotArea.PrimaryLiftNested
public import MandelbrotArea.PrimaryLiftMove
public import MandelbrotArea.PrimaryLiftLabel
public import MandelbrotArea.PrimaryLiftDisks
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
# Moving one critical value while fixing the current middle path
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

/-- Moving the last critical value on a sufficiently small central
piece fixes the whole compact middle path, and preserves all pieces
at the specified earlier depths under inverse image. -/
public theorem Tower.deep_push (h : Tower b m c ψ φ s G) (n : ℕ)
    (v : ∀ t, γ t ∉ cores m c ψ φ s G) :
    ∃ Q : ℂ ≃ₜ ℂ, Push m c (interior (piece m c ψ φ s G 0 0)) Q ∧
      (∀ t, Q (γ t) = γ t) ∧ ∀ i ≤ m, ∀ j ≤ n,
        MapsTo Q.symm (piece m c ψ φ s G i j) (piece m c ψ φ s G i j) := by
  have w : core m c ψ φ s G 0 ⊆ (range γ)ᶜ := by
    rintro _ k ⟨t,rfl⟩
    exact v t (mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨Nat.zero_le _,k⟩⟩)
  have u := h.near (Nat.zero_le m) (isCompact_range γ.continuous).isClosed.isOpen_compl w
  obtain ⟨l,e,a⟩ := (u.and (eventually_ge_atTop n)).exists
  have d := h.round (Nat.zero_le m) l
  obtain ⟨Q,g,K,k,r,q⟩ := compact_move d.opened d.connected (h.central l)
    (show (0:ℂ) ∈ interior (piece m c ψ φ s G 0 l) from h.marked (Nat.zero_le _) _)
  have sub := r.trans (interior_subset (s := piece m c ψ φ s G 0 l))
  have mn := (h.full.weak 0).piece_anti h.slice G 0
  refine ⟨Q,⟨g,K,k,r.trans (interior_mono (mn (Nat.zero_le _))),q⟩,
    fun t => q _ (fun w => e (sub w) (mem_range_self t)),?_⟩
  intro i p j t z y
  rcases eq_or_ne i 0 with rfl|pos
  · by_cases b' : Q.symm z ∈ K
    · exact mn (t.trans a) (sub b')
    have eq : Q.symm z = z := (q _ b').symm.trans (Q.apply_symm_apply z)
    rwa [eq]
  have b' := h.legs.piece_disjoint h.full.base (Nat.pos_of_ne_zero pos) p s l j
  have out := q _ (fun b => Set.disjoint_left.mp b' (sub b) y)
  rwa [show Q.symm z = z from Q.injective ((Q.apply_symm_apply z).trans out.symm)]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
