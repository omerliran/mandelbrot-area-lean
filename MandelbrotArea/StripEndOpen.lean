module

public import MandelbrotArea.StripEndCut
public import MandelbrotArea.StripEndShell
public import MandelbrotArea.StripEndEdge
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
# Filling the physical end through a shell
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U V K L D : Set ℂ}
  {f g C : ℂ → ℂ} {h s t p r a b : ℝ} {x y z : ℂ} {N : ℕ}

/-- The image of the open band fills the outside shell of some
enlargement of the given analytic disk. No boundary values of the
strip map are assumed. -/
public theorem StripEnd.fills (d : StripEnd f K p) (h : 0 < t) (l : t < 1/2) :
    ∃ V, IsOpen V ∧ IsConnected V ∧ K ⊆ V ∧
      (V ∩ f '' band t).Nonempty ∧ V \ K ⊆ f '' band t := by
  obtain ⟨C,a⟩ := d.chart
  have j := l.trans (half_lt_self one_pos)
  have r := d.level_out h l
  obtain ⟨V,v,b,k,c,w⟩ := a.shell (d.compact_level h j).isClosed
    (r.mono_left subset_union_left)
  obtain ⟨δ,g,o⟩ := d.low V v k
  obtain ⟨z,m⟩ := (band_connected (lt_min g h)).nonempty
  have x := o (band_thin (min_le_left _ _) m)
  have y := band_thin (min_le_right δ t) m
  have u := mem_image_of_mem f y
  have n := d.misses _ (band_thin j.le y)
  refine ⟨V,v,b,k,⟨_,x,u⟩,c.isPreconnected.subset_of_closure_inter_subset
    (d.image_open j.le) ⟨_,⟨x,n⟩,u⟩ ?_⟩
  rintro z ⟨m₀,y₀⟩
  rcases d.closure_image j m₀ with (a₀|a₀)|a₀
  · exact (y₀.2 a₀).elim
  · exact a₀
  exact (disjoint_left.mp w y₀.1 a₀).elim

public theorem StripEnd.domain (d : StripEnd f K p) (h : 0 < t) (l : t < 1/2) :
    IsOpen (filledStrip f K t) ∧ IsConnected (filledStrip f K t) := by
  obtain ⟨V,o,b,k,c,w⟩ := d.fills h l
  have a : V ⊆ K ∪ f '' band t := by
    intro x y
    exact or_iff_not_imp_left.mpr (fun v => w ⟨y,v⟩)
  have e : filledStrip f K t = V ∪ f '' band t :=
    Subset.antisymm (union_subset_union k Subset.rfl) (union_subset a subset_union_right)
  rw [e]
  have j := (l.trans (half_lt_self one_pos)).le
  exact ⟨o.union (d.image_open j),IsConnected.union c b
    ((band_connected h).image f (d.reg.continuousOn.mono (band_thin j)))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
