module

public import MandelbrotArea.RoundBoundBasic

/-!
# A logarithm changes after a full turn of the round annulus
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {R : ℝ} {J : ℂ → ℂ} {z : ℂ}

public theorem roundTurn_changed (p : 0 < R) (l : LogOf (band 1) (roundTurn R) J)
    (m : z ∈ band 1) : J (z+1) ≠ J z := by
  have nz := Complex.ofReal_ne_zero.mpr p.ne'
  have c : ContinuousOn (fun y => J y + turnRate*y - Complex.log R) (band 1) :=
    (l.cont.add (continuousOn_const.mul continuousOn_id)).sub continuousOn_const
  have a : ∀ y ∈ band 1, Complex.exp (J y + turnRate*y - Complex.log R) = 1 := by
    intro y hy
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log nz, l.value y hy, roundTurn,
      wind, turnRate, div_mul_cancel₀ _ (Complex.exp_ne_zero _), div_self nz]
  have e := constant_log (band_connected one_pos).isPreconnected c a ((band_step z 1).mpr m) m
  intro eq
  apply turnRate_ne
  simpa only [eq, mul_add, mul_one, sub_left_inj, add_right_inj, add_eq_left] using e

end MandelbrotArea.Periods.Renorm.Coverage.Surface
