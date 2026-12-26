module

public import MandelbrotArea.ExactTurnBasic

/-!
# Translations by multiples of the increment preserve the low image
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {i : Idx} {f g : ℂ → ℂ}
  {p r : ℝ} {n k : ℤ}

public theorem EndMap.slide_eq (d : EndMap S i f g p n) (h₀ : r < 1/2)
    (l : n ∣ k) : slide (g '' band r) (S.width i) k = g '' band r := by
  obtain ⟨j, rfl⟩ := l
  have sub : band r ⊆ band 1 := band_thin (h₀.le.trans (by norm_num))
  ext z
  change z + ((n * j : ℤ) : ℂ) * (S.width i : ℂ) ∈ g '' band r ↔ z ∈ g '' band r
  constructor
  · rintro ⟨x, hx, eq⟩
    refine ⟨_, band_translate hx (-j) p, ?_⟩
    rw [d.shift.int_step (sub hx), eq, Complex.ofReal_mul, Complex.ofReal_intCast,
      Int.cast_mul, Int.cast_neg]
    ring
  rintro ⟨x, hx, rfl⟩
  refine ⟨_, band_translate hx j p, ?_⟩
  rw [d.shift.int_step (sub hx), Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_mul]
  ring

end MandelbrotArea.Periods.Renorm.Coverage.Surface
