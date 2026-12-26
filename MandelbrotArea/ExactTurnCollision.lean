module

public import MandelbrotArea.ExactTurnBasic
import Mathlib.Tactic.NormNum

/-!
# A collision of low strip images forces divisibility of the shift
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {i : Idx} {f g : ℂ → ℂ}
  {z : ℂ} {p r : ℝ} {n k : ℤ}

public theorem EndMap.divides (d : EndMap S i f g p n) (h₀ : r < 1/2)
    (a : z ∈ g '' band r) (b : z ∈ slide (g '' band r) (S.width i) k) :
    n ∣ k := by
  obtain ⟨x,hx,rfl⟩ := a
  obtain ⟨y,hy,eq⟩ := b
  have sub : band r ⊆ band 1 := band_thin (h₀.le.trans (by norm_num))
  have same : f y = f x := by
    rw [← d.over y (sub hy), eq, (S.stripEnd i).periodic (d.into (sub hx)) k, d.over x (sub hx)]
  obtain ⟨j,hj⟩ := (d.source.fibers (band_thin h₀.le hy) (band_thin h₀.le hx)).mp same
  rw [hj, d.shift.int_step (sub hx), Complex.ofReal_mul, Complex.ofReal_intCast,
    ← mul_assoc, mul_comm (j:ℂ) (n:ℂ)] at eq
  refine ⟨j, Int.cast_injective (α := ℂ) ?_⟩
  rw [Int.cast_mul]
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (S.width_pos i).ne')
    (add_left_cancel eq.symm)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
