module

public import MandelbrotArea.StripMeanRect
public import MandelbrotArea.StripMeanHeight
public import MandelbrotArea.StripMeanTwo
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
# Horizontal mean and orientation of a strip lift
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {f g : ℂ → ℂ} {h H p q r s t x y a b : ℝ} {z : ℂ}

/-- The integral of the height is affine with slope equal to the
horizontal increment, with no assumption at either strip boundary. -/
public theorem StripShift.difference (d : StripShift f h p q)
    (u : s ∈ Ioo 0 h) (v : t ∈ Ioo 0 h) :
    heightIntegral f p t - heightIntegral f p s = (t-s)*q := by
  rw [d.integral_im v, d.integral_im u, ← Complex.sub_im, d.rect u v]
  simp

public theorem StripShift.width (d : StripShift f h p q)
    (u : 0 < h) (m : MapsTo f (band h) (band H)) : h*q ≤ p*H := by
  apply slope_limit u
  intro s hs t ht
  rw [← d.difference hs ht]
  exact (sub_le_self _ (d.pos_integral hs (fun x => (m (line_mem hs x)).1)).le).trans
    (d.le_integral ht fun x => (m (line_mem ht x)).2.le)

/-- If a lower end is preserved, the translation increment of an
analytic lift to a strip has positive sign. -/
public theorem StripShift.positive (d : StripShift f h p q)
    (u : 0 < h) (m : MapsTo f (band h) (band H))
    (b : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, MapsTo f (band δ) (band ε)) :
    0 < q := by
  apply slope_pos (J := heightIntegral f p) u d.pos
    (fun _ ht => d.pos_integral ht (fun x => (m (line_mem ht x)).1))
    (fun _ hs _ ht => d.difference hs ht)
  intro ε he
  obtain ⟨δ,hδ,low⟩ := b ε he
  obtain ⟨s,hs,t⟩ := exists_between (lt_min hδ (half_pos u))
  obtain ⟨l,g⟩ := lt_min_iff.mp t
  have st : s ∈ Ioo 0 h := ⟨hs,g.trans (half_lt_self u)⟩
  exact ⟨s,st,g,d.le_integral st fun x => (low (line_mem ⟨hs,l⟩ x)).2.le⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
