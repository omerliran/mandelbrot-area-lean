module

public import MandelbrotArea.ShoreAxisOrder
public import MandelbrotArea.ShoreAxisMap
public import MandelbrotArea.ShoreAxisLine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.AbsMax
public import Ray.Analytic.ConjConj
public import Mathlib.Topology.Piecewise

/-!
# Send one arc to the positive axis and the others to the negative axis
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

  {R ε : ℝ} {C u v : ℂ → ℂ}

  {δ : ℝ} {A J : Set ℂ}

  {l h₀ α β : ℝ}

  {L₀ R₀ : ℂ}

/-- Endpoints of a single ideal interval in positive order. -/
public structure Oriented (A : Set ℂ) (L R : ℂ) : Prop extends Ends L R where
  left_mem : L ∈ closure A \ A
  right_mem : R ∈ closure A \ A
  axis_pos : ∀ z ∈ A, ∃ t : ℝ, 0 < t ∧ target L R z = t
  axis_onto : ∀ t : ℝ, 0 < t → ∃ z ∈ A, target L R z = t

public theorem Segment.oriented (d : Segment b A l r) :
    Oriented A (arcPoint b l) (arcPoint b r) := by
  refine ⟨d.ordered,?_,?_,?_,?_⟩
  · rw [d.ends]
    exact Or.inl rfl
  · rw [d.ends]
    exact Or.inr rfl
  · intro z j
    rw [d.arc] at j
    obtain ⟨t,⟨a,h⟩,rfl⟩ := j
    refine ⟨_,?_,d.cross h.ne⟩
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr a))
      (mul_pos (sub_pos.mpr h) (sub_pos.mpr d.proper))
  intro s a
  obtain ⟨t,i,c⟩ := cross_onto d.proper a
  exact ⟨_,d.mem.mpr i,(d.cross i.2.ne).trans (congrArg (fun t : ℝ => (t:ℂ)) c)⟩

public theorem Oriented.avoids (d : Oriented A L₀ R₀) (i : z ∈ A) :
    z ≠ R₀ := ne_of_mem_of_not_mem i d.right_mem.2

public theorem Oriented.source_mem (d : Oriented A L₀ R₀) (i : 0 < t) :
    source L₀ R₀ t ∈ A := by
  obtain ⟨z,j,e⟩ := d.axis_onto t i
  rw [← e,d.undo (d.avoids j)]
  exact j

/-- Every other closed ideal interval goes to negative real numbers. -/
public theorem Oriented.negative (d : Oriented A L₀ R₀) (i : ‖z‖ = 1) (t : z ∉ closure A) :
    ∃ r : ℝ, r < 0 ∧ target L₀ R₀ z = r := by
  have n : z ≠ R₀ := (ne_of_mem_of_not_mem d.right_mem.1 t).symm
  have f : (target L₀ R₀ z).im = 0 := by
    rw [d.height,flatten_im d.right,i,one_pow,sub_self,zero_div]
  have e : target L₀ R₀ z = ((target L₀ R₀ z).re : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    rw [f,Complex.ofReal_im]
  refine ⟨_,?_,e⟩
  by_contra! a
  rcases a.eq_or_lt with h|h
  · have m : target L₀ R₀ z = target L₀ R₀ L₀ := by
      rw [e,← h,Complex.ofReal_zero]
      exact (sub_self _).symm
    have b := congrArg (source L₀ R₀) m
    rw [d.undo n,d.undo d.distinct] at b
    exact t (b.symm ▸ d.left_mem.1)
  have k := d.source_mem h
  rw [← e,d.undo n] at k
  exact t (subset_closure k)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
