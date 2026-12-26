module

public import MandelbrotArea.OppositeSpanBasic
public import MandelbrotArea.OppositeSpanTransport

/-!
# Positive scaling between endpoint coordinates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {P g : ℂ → ℂ} {L₀ R₀ z : ℂ}

/-- Evaluate the factor at the boundary coordinate 1 to see that it
is real, and at the interior coordinate i to see that it is positive. -/
public theorem ClosedDeck.positive_factor (w₀ : ClosedDeck P g) (d : Ends L₀ R₀) :
    ∃ t : ℝ, 0 < t ∧ ∀ z ∈ closedBall (0:ℂ) 1, z ≠ R₀ →
      target (g L₀) (g R₀) (g z) = (t:ℂ) * target L₀ R₀ z := by
  obtain ⟨v,f⟩ := w₀.factor d
  have b := w₀.carry d
  have edge : ‖source L₀ R₀ 1‖ = 1 := by simpa using d.source_unit 1
  have lo : 0 ≤ (1:ℂ).im := by simp
  have e := f _ (mem_closedBall_zero_iff.mpr edge.le) (d.source_avoids lo)
  rw [d.back lo,mul_one] at e
  have real : (v.re : ℂ) = v := by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im,← e,b.height,flatten_im b.right,w₀.edge _ edge,one_pow,
      sub_self,zero_div]
  have up : 0 < Complex.I.im := by simp
  have i := d.in_disk up
  have h := b.up (w₀.map.bij.mapsTo i)
  rw [f _ (ball_subset_closedBall i) (d.ne_right i),d.back up.le,Complex.mul_im,
    Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero] at h
  exact ⟨v.re,h,fun z j n ↦ by rw [real,f z j n]⟩

public theorem ClosedDeck.rank (w₀ : ClosedDeck P g) (d : Ends L₀ R₀) (i : z ∈ disk) :
    rankAt (g L₀) (g R₀) (g z) = rankAt L₀ R₀ z := by
  obtain ⟨t,p,h⟩ := w₀.positive_factor d
  rw [rankAt,rankAt,h _ (ball_subset_closedBall i) (d.ne_right i),Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,mul_div_mul_left _ _ p.ne']

end MandelbrotArea.Periods.Renorm.Coverage.Surface
