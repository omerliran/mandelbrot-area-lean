module

public import MandelbrotArea.SquareHullBasic
import MandelbrotArea.JuliaIntersection

/-!
# A square root cannot select a sheet on a connected symmetric preimage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open Visits.Rescaling.Span

variable {K S : Set ℂ} {a : ℂ}

public theorem no_even_section (k : IsConnected S) (m : MapsTo Neg.neg S S)
    (p : MapsTo (quad a) S K) (n : a ∉ K) (r : RootOn a K) : False := by
  obtain ⟨f,c,q⟩ := r
  have nz (z : ℂ) (h : z ∈ S) : z ≠ 0 := by
    rintro rfl
    exact n (by simpa [quad] using p h)
  let g : ℂ → ℂ := fun z => f (quad a z) / z
  have d : ContinuousOn g S :=
    (c.comp (((continuous_id'.pow 2).add continuous_const).continuousOn) p).div
      continuousOn_id nz
  have ne (z : ℂ) (h : z ∈ S) : (g z).re ≠ 0 := by
    have e : f (quad a z) ^ 2 = z ^ 2 := by rw [q _ (p h), quad, add_sub_cancel_right]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with b | b <;> simp [g, b, nz z h]
  obtain ⟨z,h⟩ := k.nonempty
  have u := Julia.sign k.isPreconnected (Complex.continuous_re.comp_continuousOn d)
    ne h (m h)
  have odd : g (-z) = -g z := by simp only [g, quad, neg_sq, div_neg]
  change 0 < (g z).re * (g (-z)).re at u
  rw [odd, Complex.neg_re, mul_neg] at u
  exact u.not_ge (neg_nonpos.mpr (mul_self_nonneg _))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
