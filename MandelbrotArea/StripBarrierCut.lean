module

public import MandelbrotArea.StripBarrierInt

/-!
# A maximum on a closed substrip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {f : ℂ → ℂ} {p q s t : ℝ}

/-- A real increment leaves the imaginary part unchanged, so a maximum
on one compact rectangle works on the whole closed substrip. -/
public theorem StripShift.max_middle (d : StripShift f 1 p q)
    (l : 0 < s) (u : t < 1) (m : s ≤ t) :
    ∃ z : ℂ, z.im ∈ Icc s t ∧ ∀ w : ℂ, w.im ∈ Icc s t → (f w).im ≤ (f z).im := by
  let R := Icc (0:ℝ) p ×ℂ Icc s t
  have c : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have ne : R.Nonempty := ⟨hline s 0,by simp [R,Complex.mem_reProdIm,d.pos.le,m]⟩
  have mid : ∀ {w : ℂ}, w.im ∈ Icc s t → w ∈ band 1 :=
    fun j => ⟨l.trans_le j.1,j.2.trans_lt u⟩
  have sub : R ⊆ band 1 := fun _ j => mid j.2
  obtain ⟨z,hz,maximal⟩ := c.exists_isMaxOn ne
    (Complex.continuous_im.comp_continuousOn (d.reg.continuousOn.mono sub))
  refine ⟨z,hz.2,?_⟩
  intro w hw
  obtain ⟨n,x,hx,e⟩ := reduce_point d.pos w
  have j : w + (n:ℂ)*(p:ℂ) ∈ R := by
    rw [e]
    simpa [R,Complex.mem_reProdIm] using And.intro hx hw
  simpa [d.int_step (mid hw) n] using maximal j

end MandelbrotArea.Periods.Renorm.Coverage.Surface
