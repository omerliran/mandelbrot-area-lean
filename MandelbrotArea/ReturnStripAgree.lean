module

public import MandelbrotArea.ReturnStripBasic

/-!
# Agreement of the two regular lifts on the low strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {S : Layout (Fin (m+1))} {x z : ℂ} {K : Set ℂ} {h : ℝ} {H g : ℂ → ℂ}

public theorem ReturnPair.agree (p : ReturnPair S x K h)
    (d : ReturnInverse x m (S.pool 0 h) H)
    (e₀ : OverStrip S 0 x (m+1) g)
    (a₀ : z ∈ band h) (l : h < 1/2) (u : quad x (g z) = H (S.strip 0 z)) :
    ∀ w ∈ band h, quad x (g w) = H (S.strip 0 w) := by
  have sub := band_thin (l.trans (half_lt_self one_pos)).le
  have into : MapsTo (S.strip 0) (band h) (S.pool 0 h) :=
    fun _ hw => .inr (mem_image_of_mem _ hw)
  have c : Continuous (quad x) := by simpa only [iterate_one] using raw_cont x 1
  have eq : EqOn (quad x ∘ g) (H ∘ S.strip 0) (band h) := by
    refine raw_unique (x := x) m (band_convex h).isPreconnected
      (c.comp_continuousOn (e₀.map.reg.continuousOn.mono sub))
      (d.reg.continuousOn.comp ((S.strip_reg 0).continuousOn.mono sub) into) ?_ ?_ a₀ u
    · intro w hw
      rw [comp_apply, comp_apply, ← iterate_succ_apply, e₀.over w (sub hw), d.over _ (into hw)]
    · intro w hw
      rw [rawBad, mem_preimage, comp_apply, d.over _ (into hw)]
      exact disjoint_left.mp p.avoid (into hw)
  exact fun _ hw => eq hw

end MandelbrotArea.Periods.Renorm.Coverage.Surface
