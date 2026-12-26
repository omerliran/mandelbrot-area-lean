module

public import MandelbrotArea.BoundaryTrailBasic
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
# Orbits kept through a prescribed test depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {u : Ultrafilter ℂ}
  {P Q : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)}

public lemma cut_zero : cut m x Y 0 = Y := by
  ext z
  simp [cut]

public lemma cut_mono (p : Y ⊆ Y') (q : i ≤ j) :
    cut m x Y j ⊆ cut m x Y' i := fun _ h l t => p (h l (t.trans q))

public lemma cut_sub : cut m x Y i ⊆ Y := fun _ h => h 0 (Nat.zero_le _)

public lemma cut_succ : cut m x Y (i+1) = Y ∩ (normalized m x) ⁻¹' cut m x Y i := by
  ext z
  constructor
  · intro h
    refine ⟨cut_sub h,fun j p => ?_⟩
    rw [← iterate_succ_apply]
    exact h _ (by omega)
  rintro ⟨h,t⟩ (_|j) p
  · exact h
  rw [iterate_succ_apply]
  exact t j (by omega)

public lemma cut_mark (v : dyn x m ≠ 0) :
    (mark m j).eval x ∈ cut m x Y i ↔ ∀ l ≤ i, (mark m (j+l)).eval x ∈ Y := by
  simp only [cut,mem_ofPred_eq,mark_orbit v]

public lemma survive_cut : survives m x ψ (i+1) = cut m x (ψ '' disk) i := by
  simp only [survives,cut,Nat.lt_succ_iff]

public lemma Inner.next (h : Inner m x E V Y) (i : ℕ) :
    cut m x Y (i+1) = E ∩ (normalized m x) ⁻¹' cut m x Y i := by
  rw [cut_succ]
  exact Subset.antisymm (inter_subset_inter_left _ h.sub)
    (fun _ w => ⟨h.nest ⟨w.1,preimage_mono cut_sub w.2⟩,w.2⟩)

public lemma Inner.deeper (h : Inner m x E V Y)
    (r : E ∩ (normalized m x) ⁻¹' Y ⊆ Y') (i : ℕ) :
    cut m x Y (i+1) ⊆ cut m x Y' i := by
  intro z u j q
  apply r
  refine ⟨h.sub (u j (by omega)),?_⟩
  rw [mem_preimage,← iterate_succ_apply' (normalized m x) j]
  exact u _ (by omega)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
