module

public import MandelbrotArea.ShoreChartCoords
public import MandelbrotArea.ShoreChartSide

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
# Two distinct endpoints in any chart away from the arc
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

/-- Cutting the circle outside the closure makes the arc bounded.
The two endpoints are obtained from an ordinary open real interval. -/
public theorem Bank.segment (d : Bank ε u) (q : ‖b‖ = 1) (i : b ∉ closure (shore u)) :
    ∃ l r : ℝ, Segment b (shore u) l r := by
  have c : ContinuousOn (linearize b) (closure (shore u)) :=
    fun _ j => (linearize_cont (ne_of_mem_of_not_mem j i)).continuousWithinAt
  have w := d.connected.image _ (c.mono subset_closure)
  have a := d.compact.image_of_continuousOn c
  have s : linearize b '' shore u ⊆ linearize b '' closure (shore u) :=
    image_mono subset_closure
  have t : ∀ z ∈ shore u, arcPoint b (linearize b z) = z :=
    fun _ j => arcPoint_linearize q (ne_of_mem_of_not_mem (subset_closure j) i)
      (mem_sphere_zero_iff_norm.mp (d.bound j))
  have o : IsOpen (linearize b '' shore u) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,j,rfl⟩
    have p : Tendsto (arcPoint b) (𝓝 (linearize b z)) (𝓝 z) := by
      simpa only [t z j] using (arcPoint_cont b).tendsto (linearize b z)
    filter_upwards [p.eventually (d.exposed j)] with x h
    exact ⟨_,h (arcPoint_unit q x),linearize_arcPoint q x⟩
  obtain ⟨l,r,f,g⟩ := bounded_interval w o (a.bddBelow.mono s) (a.bddAbove.mono s)
  have e : shore u = arcPoint b '' Ioo l r := by
    rw [← g,image_image]
    exact (image_congr (show EqOn (fun z => arcPoint b (linearize b z)) id (shore u)
      from fun _ j => t _ j)).trans (image_id _) |>.symm
  exact ⟨l,r,q,f,e,by rw [e,closure_interval (arcPoint_cont b) f]⟩

public theorem Segment.mem (d : Segment b A l r) :
    arcPoint b s ∈ A ↔ s ∈ Ioo l r := by
  rw [d.arc]
  constructor
  · rintro ⟨t,j,e⟩
    exact arcPoint_inj d.pole e ▸ j
  exact fun i => mem_image_of_mem _ i

public theorem Segment.closed (d : Segment b A l r) :
    arcPoint b s ∈ closure A ↔ s ∈ Icc l r := by
  rw [d.full]
  constructor
  · rintro ⟨t,j,e⟩
    exact arcPoint_inj d.pole e ▸ j
  exact fun i => mem_image_of_mem _ i

public theorem Segment.both (d : Segment b A l r) (m : Segment b J α β)
    (a : Disjoint A J) : Disjoint (Ioo l r) (Ioo α β) :=
  disjoint_left.mpr fun _ i j => disjoint_left.mp a (d.mem.mpr i) (m.mem.mpr j)

public theorem Segment.ends (d : Segment b A l r) :
    closure A \ A = {arcPoint b l, arcPoint b r} := by
  ext z
  constructor
  · rintro ⟨j,h⟩
    rw [d.full] at j
    obtain ⟨s,⟨p,q⟩,rfl⟩ := j
    rcases p.eq_or_lt with e|e
    · exact Or.inl (congrArg (arcPoint b) e.symm)
    rcases q.eq_or_lt with f|f
    · exact Or.inr (congrArg (arcPoint b) f)
    exact (h (d.mem.mpr ⟨e,f⟩)).elim
  rintro (rfl|h)
  · exact ⟨d.closed.mpr ⟨le_rfl,d.proper.le⟩,fun i => lt_irrefl _ (d.mem.mp i).1⟩
  rw [show z = arcPoint b r from h]
  exact ⟨d.closed.mpr ⟨d.proper.le,le_rfl⟩,fun i => lt_irrefl _ (d.mem.mp i).2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
