module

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
/-!
# Coverage by finite tests on normalized disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

/-- Transport in the complement of the physical marked orbit, and
two families of paths in the normalized plane along the frontier. -/
public structure Paths (b : Sizes) (m n : ℕ) (c : ℂ) : Prop where
  carry : Carry m (patch b m c n)
  first : ∀ j, 2 ≤ j → j ≤ n →
    RatioCarry (frontier (patch b m c n)) (mark m 1).eval (mark m j).eval
  last : ∀ i < n, i*2 ≤ n →
    RatioCarry (frontier (patch b m c n)) (mark m i).eval (mark m n).eval

/-- The parameter windows and their common frontier distance can be
deduced from return disks. Only the replacement test and the path
comparisons use further geometric information at neighboring parameters. -/
public theorem frames_suffice (b : Sizes) (J : ℕ) (p : 0 < k) :
    ∃ N : ℕ, k ≤ N ∧ ∀ c : ℂ,
      (∃ᶠ m : ℕ in atTop, c ∈ admits b m N ∧
        ∀ n, k ≤ n → n ≤ N → Recovery b m n J c ∧ Paths b m n c) → Ample c := by
  obtain ⟨δ,d,e⟩ := exit_separation b J
  obtain ⟨N,q,H⟩ := regions_suffice b.pos d p
  refine ⟨N,q,fun c h => H c (h.mono ?_)⟩
  rintro m ⟨s,l⟩
  refine ⟨patch b m c,?_,fun _ _ _ v _ => patch_mono v⟩
  intro n u v
  obtain ⟨a,w⟩ := l n u v
  have t := admits_mono v s
  refine ⟨mem_connectedComponentIn t,patch_open,isPreconnected_connectedComponentIn,
    patch_bounded,?_,w.carry,?_,w.first,w.last⟩
  · intro x r
    obtain ⟨_,_,f⟩ := patch_sub r
    exact ⟨_,_,f.itinerary⟩
  intro i o x r
  obtain ⟨_,_,f⟩ := patch_weak (frontier_subset_closure r)
  exact e f (a.exits t r f) i o

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
