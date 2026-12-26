module

public import MandelbrotArea.StripCollarBasic

/-!
# The image of a thin collar in strip coordinates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {ε δ k : ℝ} {P u g : ℂ → ℂ} {L₀ R₀ : ℂ}

public theorem Circuit.post_repeats (d : Circuit P u ε L₀ R₀ k g) (a : Bank ε u) (b₀ : δ ≤ ε) :
    Repeats (stride k) (adjust L₀ R₀ u '' band δ) := by
  have step {w : ℂ} (j : w ∈ band δ) :
      adjust L₀ R₀ u (w+1) = adjust L₀ R₀ u w + (stride k : ℂ) :=
    d.upper_step a (band_thin b₀ j)
  intro z
  constructor
  · rintro ⟨w,j,rfl⟩
    exact ⟨w+1,(band_step w δ).mpr j,step j⟩
  rintro ⟨w,j,e⟩
  have m : w-1 ∈ band δ := (band_step _ _).mp (by rwa [sub_add_cancel])
  have t := step m
  rw [sub_add_cancel,e] at t
  exact ⟨w-1,m,add_right_cancel t.symm⟩

/-- Points just above the real axis return to the lifted collar
through the continuous inverse strip chart. -/
public theorem Circuit.post_local (d : Circuit P u ε L₀ R₀ k g) (a : Bank ε u)
    (b₀ : 0 < δ) (x : ℂ) (i : x ∈ axis) :
    ∀ᶠ z in 𝓝 x, 0 < z.im → z ∈ adjust L₀ R₀ u '' band δ := by
  have cont := (d.ordered.reverse_axis_reg x i).continuousAt
  have near := cont.eventually (a.near (d.ordered.from_axis i) b₀)
  have o : IsOpen {z : ℂ | z.im < 1} := isOpen_lt Complex.continuous_im continuous_const
  have low : x.im < 1 := (show x.im = 0 from i).trans_lt zero_lt_one
  filter_upwards [near,o.mem_nhds low] with z h j
  intro pos
  have m : z ∈ band 1 := ⟨pos,j⟩
  obtain ⟨w,b,e⟩ := h (d.ordered.to_disk m)
  exact ⟨w,b,(congrArg (channel L₀ R₀) e).trans (d.ordered.reverse_level (.inl m))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
