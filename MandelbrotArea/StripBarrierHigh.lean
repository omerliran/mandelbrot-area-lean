module

public import MandelbrotArea.StripBarrierCap
public import MandelbrotArea.StripBarrierStrict
public import MandelbrotArea.StripBarrierSign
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
# A high tail above the attained top line
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {f g : ℂ → ℂ} {p q s t u v a b c r : ℝ} {x y z : ℂ} {n : ℤ}
/-- The top tail lies strictly above the highest guaranteed line
in the image. Otherwise both tails would be below an attained
level, contradicting the strict barrier. -/
public theorem StripWindow.high (d : StripWindow f p q a b) :
    ∃ t < (1:ℝ), ∀ z ∈ band 1, t < z.im → b < (f z).im := by
  obtain ⟨t,e,k⟩ := d.cap
  obtain ⟨s,l,j⟩ := d.low
  refine ⟨t,e,fun z m u => ?_⟩
  by_contra! r
  have hi (w : ℂ) (h : w ∈ band 1) (v : t < w.im) : (f w).im < b := by
    by_contra! i
    let T := band 1 ∩ {x : ℂ | t < x.im}
    have p : IsPreconnected T :=
      ((band_convex 1).inter (convex_halfSpace_im_gt t)).isPreconnected
    have c : ContinuousOn (fun x => (f x).im) T :=
      Complex.continuous_im.comp_continuousOn (d.reg.continuousOn.mono inter_subset_left)
    obtain ⟨y,y₀,y₁⟩ := p.intermediate_value (show z ∈ T from ⟨m,u⟩)
      (show w ∈ T from ⟨h,v⟩) c (show b ∈ Icc (f z).im (f w).im from ⟨r,i⟩)
    exact (k y y₀.1 y₁).not_gt y₀.2
  have bound := d.barrier l e (fun w h v => (j (show w ∈ band s from ⟨h.1,v⟩)).2.trans d.span) hi
  obtain ⟨x,hx,h⟩ := d.fill (show hline b 0 ∈ {z : ℂ | a ≤ z.im ∧ z.im ≤ b} by
    simp only [mem_ofPred_eq,hline_im]; exact ⟨d.span.le,le_rfl⟩)
  have q := bound x hx
  rw [h,hline_im] at q
  exact (lt_irrefl _ q)

public theorem StripWindow.positive (d : StripWindow f p q a b) : 0 < q := d.sign d.high

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
