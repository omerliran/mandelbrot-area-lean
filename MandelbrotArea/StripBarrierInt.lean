module

public import MandelbrotArea.StripBarrierBasic

/-!
# Integer translates of a strip lift

Subtract the linear increment along the orbit of any point. The result
has period one on the integers. Injectivity excludes zero increment.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {f : ℂ → ℂ} {p q a b : ℝ} {z : ℂ}

public theorem StripShift.int_step (d : StripShift f 1 p q) (h : z ∈ band 1) (n : ℤ) :
    f (z + (n:ℂ)*(p:ℂ)) = f z + (n:ℂ)*(q:ℂ) := by
  have t : Periodic (fun m : ℤ => f (z + (m:ℂ)*(p:ℂ)) - (m:ℂ)*(q:ℂ)) 1 := by
    intro m
    simp only [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc]
    rw [d.step _ (band_translate h m _),add_sub_add_right_eq_sub]
  apply sub_eq_iff_eq_add.mp
  simpa using t.int_mul_eq n

public theorem StripWindow.nonzero (d : StripWindow f p q a b) : q ≠ 0 := by
  intro e
  obtain ⟨x,h⟩ := (band_connected one_pos).nonempty
  have v : f (x+p) = f x := by rw [d.step _ h,e,Complex.ofReal_zero,add_zero]
  have u := d.inj ((band_shift _ p _).mpr h) h v
  exact d.pos.ne' (Complex.ofReal_eq_zero.mp (add_left_cancel (u.trans (add_zero x).symm)))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
