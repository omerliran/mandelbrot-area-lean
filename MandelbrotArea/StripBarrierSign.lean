module

public import MandelbrotArea.StripBarrierBasic

/-!
# The height integral increases from the lower to the upper tail
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {f : ℂ → ℂ} {p q a b : ℝ}

public theorem StripWindow.sign (d : StripWindow f p q a b)
    (k : ∃ t < (1:ℝ), ∀ z ∈ band 1, t < z.im → b < (f z).im) : 0 < q := by
  obtain ⟨δ,hδ,low⟩ := d.low
  obtain ⟨u,hu,high⟩ := k
  obtain ⟨s,hs,v⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨l,r⟩ := lt_min_iff.mp v
  obtain ⟨t,w,ht⟩ := exists_between (max_lt r hu)
  obtain ⟨st,ut⟩ := max_lt_iff.mp w
  have i : s ∈ Ioo (0:ℝ) 1 := ⟨hs,r⟩
  have j : t ∈ Ioo (0:ℝ) 1 := ⟨hs.trans st,ht⟩
  have c : heightIntegral f p s ≤ p*a :=
    d.le_integral i fun x => (low (line_mem ⟨hs,l⟩ x)).2.le
  have e : p*b ≤ heightIntegral f p t := by
    calc
      p*b = ∫ _ : ℝ in 0..p, b := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      _ ≤ heightIntegral f p t := by
        apply intervalIntegral.integral_mono_on d.pos.le intervalIntegrable_const
          ((Complex.continuous_im.comp (d.cont j)).intervalIntegrable _ _)
        intro x _
        exact (high _ (line_mem j x) (by simpa using ut)).le
  apply pos_of_mul_pos_right _ (sub_pos.mpr st).le
  rw [← d.difference i j]
  exact sub_pos.mpr ((c.trans_lt (mul_lt_mul_of_pos_left d.span d.pos)).trans_le e)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
