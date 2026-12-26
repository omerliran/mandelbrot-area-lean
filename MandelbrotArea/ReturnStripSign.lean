module

public import MandelbrotArea.ReturnStripBasic
import Mathlib.Topology.Algebra.Field

/-!
# The return strip changes by a constant sign after one period
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {x : ℂ} {h : ℝ} {S : Layout (Fin (m+1))}
  {K : Set ℂ} {H g : ℂ → ℂ}

public theorem ReturnStrip.sign (d : ReturnStrip S x K h H g)
    (e₀ : ∀ z ∈ band 1, quad x (g (z+S.width 0)) = quad x (g z)) :
    (∀ z ∈ band 1, g (z+S.width 0) = g z) ∨
    (∀ z ∈ band 1, g (z+S.width 0) = -g z) := by
  let shift := fun z : ℂ => z + S.width 0
  have into : MapsTo shift (band 1) (band 1) := fun _ hz => (band_shift _ _ _).mpr hz
  have c := d.over.map.reg.continuousOn
  have cs : ContinuousOn shift (band 1) := continuousOn_id.add continuousOn_const
  have sq : EqOn ((g ∘ shift)^2) (g^2) (band 1) := by
    intro z hz
    change g (shift z)^2 = g z^2
    exact add_right_cancel (e₀ z hz)
  rcases (band_connected one_pos).isPreconnected.eq_or_eq_neg_of_sq_eq
      (c.comp cs into) c sq (fun {_} hz => d.nonzero hz) with plus | minus
  · exact .inl fun _ hz => plus hz
  · exact .inr fun _ hz => minus hz

end MandelbrotArea.Periods.Renorm.Coverage.Surface
