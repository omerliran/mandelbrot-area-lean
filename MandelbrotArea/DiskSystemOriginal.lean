module

public import MandelbrotArea.DiskSystemApart
public import MandelbrotArea.DiskSystemScale
public import MandelbrotArea.DiskSystemSizes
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
# Qualitative strict charts from the primitive return alone
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- A primitive level itself gives a strict witness for every depth.
Here the sizes may depend on the level. The filled continuum is unchanged. -/
public theorem primitive_full (h : Primitive c (m+1) U V) :
    ∃ b ψ φ, Full b m c ψ φ ∧
      filled ((quad c)^[m+1]) (physical m c '' (ψ '' disk)) =
        filled ((quad c)^[m+1]) U ∧
      closure (physical m c '' (φ '' disk)) ⊆ ball (0:ℂ) 5 := by
  obtain ⟨E,D,q,e,v⟩ := primitive_tower h
  obtain ⟨ψ,φ,r,u,t⟩ := q.frame
  obtain ⟨k,s⟩ := normalized_subset r.ne u t q.returnMap.relatively_compact q.returnMap.inside
  have hx : HasReturn c m := ⟨U,V,h.restriction,h.critical⟩
  have p : ‖c‖ ≤ 2 := critical_bound hx.mem 0
  have a : Bornology.IsBounded (φ '' disk) := by
    rw [scale_back r.ne t]
    have f : IsCompact (closure D) := (isBounded_ball.subset (subset_closure.trans v)).isCompact_closure
    exact (f.image (continuous_const.mul continuous_id' :
      Continuous (fun z : ℂ => dyn c m * z))).isBounded.subset (image_mono subset_closure)
  have n : 0 ∈ filled ((quad c)^[m+1]) E := e.symm ▸ h.critical
  have visits (j : ℕ) : (mark m j).eval c ∈ ψ '' disk := by
    rw [scale_back r.ne u,eval_mark]
    exact mem_image_of_mem _ (n j)
  obtain ⟨b,f⟩ := r.full (by linarith) k s a visits
  exact ⟨b,ψ,φ,f,by rw [u,e],by rw [t]; exact v⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
