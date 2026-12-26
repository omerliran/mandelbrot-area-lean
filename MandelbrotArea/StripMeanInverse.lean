module

public import MandelbrotArea.StripMeanBasic

/-!
# Inverse strip shifts on a horizontal band in the image
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {f : ℂ → ℂ} {h p q a b : ℝ}

/-- Move the included band down to height zero and invert the shift there. -/
public theorem StripShift.inverse (d : StripShift f h p q) (e : 0 < q)
    (i : InjOn f (band h)) (k : {w : ℂ | a < w.im ∧ w.im < b} ⊆ f '' band h) :
    ∃ g, StripShift g (b-a) q p ∧ MapsTo g (band (b-a)) (band h) := by
  let T : ℂ → ℂ := fun z => z + (a:ℂ) * Complex.I
  have sub : MapsTo T (band (b-a)) (f '' band h) := by
    intro z hz
    apply k
    have im : (T z).im = z.im + a := by simp [T]
    exact ⟨by rw [im]; exact lt_add_of_pos_left _ hz.1,
      by rw [im]; exact (lt_sub_iff_add_lt).mp hz.2⟩
  have reg : AnalyticOnNhd ℂ T (band (b-a)) :=
    fun _ _ => analyticAt_id.add analyticAt_const
  have inv : AnalyticOnNhd ℂ (invFunOn f (band h)) (f '' band h) := by
    rintro _ ⟨z, hz, rfl⟩
    exact inverse_analytic (band_open h) i hz (d.reg z hz)
  let g := invFunOn f (band h) ∘ T
  have m : MapsTo g (band (b-a)) (band h) := fun _ hz => (invFunOn_pos (sub hz)).1
  have right : ∀ z ∈ band (b-a), f (g z) = T z := fun _ hz => (invFunOn_pos (sub hz)).2
  refine ⟨g, ⟨e, inv.comp reg sub, ?_⟩, m⟩
  intro z hz
  have v : z + (q:ℂ) ∈ band (b-a) := by simpa [band] using hz
  have u : g z + (p:ℂ) ∈ band h := by simpa [band] using m hz
  apply i (m v) u
  rw [right _ v, d.step _ (m hz), right _ hz]
  exact add_right_comm _ _ _

end MandelbrotArea.Periods.Renorm.Coverage.Surface
