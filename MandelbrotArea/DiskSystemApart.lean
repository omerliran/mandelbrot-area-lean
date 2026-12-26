module

public import MandelbrotArea.DiskSystemSeparate
public import MandelbrotArea.CollarGermInner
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
# A separated physical tower at each primitive period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- Shrinking an actual primitive return leaves its filled continuum
unchanged and makes all intermediate images disjoint from the entire target. -/
public theorem primitive_tower (h : Primitive c (m+1) U V) :
    ∃ E D, ApartReturn m c E D ∧ filled ((quad c)^[m+1]) E = filled ((quad c)^[m+1]) U ∧
      closure D ⊆ ball (0:ℂ) 5 := by
  obtain ⟨W,o,k,t,b⟩ := primitive_apart h
  obtain ⟨E,D,a,g,v,_⟩ := Parapuzzle.Collar.inner h.restriction h.critical o k
  have sub : D ⊆ W := subset_closure.trans (v.trans inter_subset_right)
  have u := (subset_closure.trans a.inside).trans sub
  refine ⟨E,D,⟨a,?_,?_⟩,g,v.trans (inter_subset_right.trans t)⟩
  · intro i j _ l p
    exact (b i j l p).mono (image_mono u) (image_mono u)
  intro i p q
  have y := b 0 i p q
  rw [iterate_zero,image_id] at y
  exact y.symm.mono (image_mono u) sub

public lemma scale_back (v : dyn c m ≠ 0) (p : physical m c '' E = U) :
    E = (fun z => dyn c m * z) '' U := by
  rw [← p,image_image]
  simp only [physical,mul_div_cancel₀ _ v,image_id']

public lemma normalized_subset (v : dyn c m ≠ 0) (p : physical m c '' E = U)
    (q : physical m c '' D = V) (k : IsCompact (closure U)) (s : closure U ⊆ V) :
    IsCompact (closure E) ∧ closure E ⊆ D := by
  have t := k.image (continuous_const.mul continuous_id' :
    Continuous (fun z : ℂ => dyn c m * z))
  rw [scale_back v p,scale_back v q]
  exact ⟨t.closure_of_subset (image_mono subset_closure),
    (closure_minimal (image_mono subset_closure) t.isClosed).trans (image_mono s)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
