module

public import MandelbrotArea.StripWindingBasic

/-!
# The logarithmic increment along a horizontal period
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {f Lₛ : ℂ → ℂ} {r : ℝ} {z w : ℂ}

/-- The increment of a continuous logarithm over a period is independent
of the starting point in the strip. -/
public theorem LogOf.increment (h : LogOf (band 1) f Lₛ)
    (p : ∀ z ∈ band 1, f (z + (r:ℂ)) = f z) (i : z ∈ band 1) (j : w ∈ band 1) :
    Lₛ (z + (r:ℂ)) - Lₛ z = Lₛ (w + (r:ℂ)) - Lₛ w := by
  have m : MapsTo (fun x : ℂ => x + (r:ℂ)) (band 1) (band 1) :=
    fun x hx => (band_shift x r 1).mpr hx
  have c : ContinuousOn (fun x : ℂ => Lₛ (x + (r:ℂ)) - Lₛ x) (band 1) :=
    (h.cont.comp (continuousOn_id.add continuousOn_const) m).sub h.cont
  refine constant_log (band_connected zero_lt_one).isPreconnected c ?_ i j
  intro x hx
  have e : Complex.exp (Lₛ (x + (r:ℂ))) = Complex.exp (Lₛ x) :=
    (h.value _ (m hx)).trans ((p x hx).trans (h.value x hx).symm)
  rw [Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
