module

public import MandelbrotArea.CommonReturnTrails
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
# Comparing the central paths in the physical plane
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

/-- Physical paths coming from any weak source disk at this parameter. -/
@[expose] public def centralChoices (b : Sizes) (m n : ℕ) (x : ℂ) : Set C(I,ℂ) :=
  {γ | ∃ ψ φ, Weak b m n x ψ φ ∧
    γ ∈ trails (critical m x) 0 (physical m x '' (ψ '' disk))}

public lemma central_trails :
    centralPaths m x = trails (critical m x) 0 (avoid m critical x) := by
  ext γ
  simp only [centralPaths,trails,avoid,mem_ofPred_eq]
  exact and_congr_right (fun _ => and_congr_right fun _ =>
    ⟨fun h t i p => h i p t,fun h i p t => h t i p⟩)

public lemma Weak.round (h : Weak b m n x ψ φ) :
    Round (physical m x '' (ψ '' disk)) :=
  ⟨_,physical_map h.base.source h.base.ne⟩

public lemma Weak.no_intermediate (h : Weak b m n x ψ φ) :
    physical m x '' (ψ '' disk) ⊆ avoid m critical x := by
  intro z p i r e
  have t := h.return_map.inside (subset_closure p)
  rw [e] at t
  exact disjoint_left.mp (h.base.outside (i+1) (by omega) r)
    ⟨0,h.return_map.critical_mem,(eval_critical (i+1) x).symm.trans (eval_succ i x)⟩ t

public lemma Weak.value_mem (h : Weak b m n x ψ φ) (r : 1 < n) :
    critical m x ∈ physical m x '' (ψ '' disk) :=
  ⟨_, image_mono b.inner_disk (h.early 1 r),by rw [physical,mark_one,mul_div_cancel_left₀ _ h.base.ne]⟩

public lemma mark_orbit (v : dyn x m ≠ 0) (i j : ℕ) :
    (normalized m x)^[j] ((mark m i).eval x) = (mark m (i+j)).eval x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',ih,Nat.add_succ,mark_next v]

public lemma Weak.delay (h : Weak b m n x ψ φ) (p : i+k ≤ n) :
    (mark m i).eval x ∈ survives m x ψ k := by
  intro j q
  rw [mark_orbit h.base.ne]
  exact image_mono b.inner_disk (h.early _ (by omega))

/-- The common depth puts the return value in the same component
as zero even in the original coordinates. -/
public theorem central_overlap (b : Sizes) :
    ∃ k : ℕ, 1 < k ∧ ∀ {m n : ℕ} {x : ℂ} {ψ φ g f : ℂ → ℂ}, k ≤ n →
      Weak b m n x ψ φ → Weak b m n x g f →
      critical m x ∈ connectedComponentIn
        ((physical m x '' (ψ '' disk)) ∩ (physical m x '' (g '' disk))) 0 := by
  obtain ⟨K,p,w⟩ := common_depth b
  refine ⟨1+K,by omega,?_⟩
  intro m n x ψ φ g f q h t
  let C := connectedComponentIn (ψ '' disk ∩ g '' disk) 0
  have z : (0:ℂ) ∈ C := mem_connectedComponentIn
    ⟨⟨0,Charts.center_mem,h.base.zero⟩,⟨0,Charts.center_mem,t.base.zero⟩⟩
  have y : (mark m 1).eval x ∈ C := w m n (by omega) x ψ φ g f h t (h.delay q)
  have con : IsPreconnected (physical m x '' C) :=
    isPreconnected_connectedComponentIn.image _ (continuous_id'.div_const _).continuousOn
  have e : (0:ℂ) ∈ physical m x '' C := ⟨0,z,by simp [physical]⟩
  apply con.subset_connectedComponentIn e
  · exact subset_inter (image_mono ((connectedComponentIn_subset _ _).trans inter_subset_left))
      (image_mono ((connectedComponentIn_subset _ _).trans inter_subset_right))
  exact ⟨_,y,by rw [physical,mark_one,mul_div_cancel_left₀ _ h.base.ne]⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
