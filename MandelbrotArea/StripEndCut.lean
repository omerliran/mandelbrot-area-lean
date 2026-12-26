module

public import MandelbrotArea.StripEndCompact
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Controlling the closure by compact truncations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U V K L D : Set ℂ}
  {f g C : ℂ → ℂ} {h s t p r a b : ℝ} {x y z : ℂ} {N : ℕ}

/-- Above any prescribed neighborhood of the closed disk only a
compact part of the open band, with its upper edge, is needed. -/
public theorem StripEnd.truncate (d : StripEnd f K p) (o : IsOpen U) (m : K ⊆ U)
    (t : ℝ) : ∃ s > 0, f '' band t ⊆ U ∪ f '' {z | (z:ℂ).im ∈ Icc s t} := by
  obtain ⟨s,a,b⟩ := d.low U o m
  refine ⟨s,a,?_⟩
  rintro _ ⟨z,v,rfl⟩
  rcases lt_or_ge z.im s with h|h
  · exact .inl (b (show z ∈ band s from ⟨v.1,h⟩))
  exact .inr ⟨z,⟨h,v.2.le⟩,rfl⟩

public theorem StripEnd.disk_compact (d : StripEnd f K p) : IsCompact K := by
  obtain ⟨_,t⟩ := d.chart
  exact t.compact

public theorem StripEnd.bounded (d : StripEnd f K p) (l : t < 1) :
    Bornology.IsBounded (filledStrip f K t) := by
  obtain ⟨R,v⟩ := d.disk_compact.isBounded.subset_ball (0:ℂ)
  obtain ⟨s,x,y⟩ := d.truncate isOpen_ball v t
  exact (isBounded_ball.union (d.compact_band x l).isBounded).subset
    (union_subset (v.trans subset_union_left) y)

public theorem StripEnd.closure_image (d : StripEnd f K p) (l : t < 1) :
    closure (f '' band t) ⊆ filledStrip f K t ∪ stripLevel f t := by
  intro z v
  by_cases k : z ∈ K
  · exact .inl (.inl k)
  have e : Disjoint K {z} := disjoint_singleton_right.mpr k
  obtain ⟨U,V,o,a,b,c,w⟩ := normal_separation d.disk_compact.isClosed
    isClosed_singleton e
  obtain ⟨s,h,n⟩ := d.truncate o b t
  have q : z ∈ V := c (mem_singleton z)
  have m : f '' band t ⊆ Vᶜ ∪ f '' {z | (z:ℂ).im ∈ Icc s t} :=
    n.trans (union_subset_union (fun _ x y => disjoint_left.mp w x y) Subset.rfl)
  have u := closure_minimal m (a.isClosed_compl.union (d.compact_band h l).isClosed) v
  obtain ⟨x,hx,rfl⟩ := u.resolve_left (fun x => x q)
  have j : x.im ∈ Icc s t := hx
  rcases j.2.eq_or_lt with r|r
  · exact .inr ⟨x.re,congrArg f (Complex.ext (hline_re _ _) ((hline_im _ _).trans r.symm))⟩
  exact .inl (.inr ⟨x,⟨h.trans_le j.1,r⟩,rfl⟩)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
