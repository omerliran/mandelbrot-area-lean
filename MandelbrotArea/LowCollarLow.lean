module

public import MandelbrotArea.LowCollarBasic
import Mathlib.Tactic.NormNum

/-!
# Lower strip heights along connected lifts
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {U : Set ℂ} {x y : ℂ} {f : ℂ → ℂ}

/-- The lower half-strip height is determined by the physical point. -/
public theorem Layout.same_height (S : Layout Idx) (i : Idx)
    (a : x ∈ band (1/2)) (b : y ∈ band (1/2))
    (e : S.strip i x = S.strip i y) : x.im = y.im := by
  obtain ⟨n, rfl⟩ := (S.fibers i a b).mp e
  simp [Complex.mul_im]

/-- A connected lift starting in the lower quarter cannot pass through
height one quarter while its projection stays in the lower collar. -/
public theorem Layout.stays_low (S : Layout Idx) (i : Idx)
    (o : IsPreconnected U) (c : ContinuousOn f U) (m : MapsTo f U (band 1))
    (r : ∀ z ∈ U, S.strip i (f z) ∈ S.strip i '' band (1/4))
    (b : x ∈ U) (d : f x ∈ band (1/4)) : MapsTo f U (band (1/4)) := by
  intro y hy
  refine ⟨(m hy).1, ?_⟩
  by_contra! high
  obtain ⟨z, hz, e⟩ := o.intermediate_value b hy (Complex.continuous_im.comp_continuousOn c)
    (show (1/4 : ℝ) ∈ Icc (f x).im (f y).im from ⟨d.2.le, high⟩)
  change (f z).im = 1/4 at e
  obtain ⟨w, hw, p⟩ := r z hz
  have lt : (1/4 : ℝ) < 1/2 := by norm_num
  have same := S.same_height i ⟨hw.1, hw.2.trans lt⟩ ⟨(m hz).1, e ▸ lt⟩ p
  exact hw.2.ne (same.trans e)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
