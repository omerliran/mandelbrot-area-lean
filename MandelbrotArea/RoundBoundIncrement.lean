module

public import MandelbrotArea.RoundBoundBasic
import Mathlib.Tactic.Ring

/-!
# A narrow target strip excludes every nonzero integer increment
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {g : ℂ → ℂ} {h w : ℝ} {n : ℤ}

public theorem StripShift.zero_increment
    (d : StripShift g 1 1 (n*w)) (v₀ : MapsTo g (band 1) (band h)) (u₀ : h < w) :
    n = 0 := by
  let f := fun z => (h:ℂ)*Complex.I - g z
  have shift : StripShift f 1 1 (-(n*w)) := by
    refine ⟨one_pos, fun z hz => analyticAt_const.sub (d.reg z hz), ?_⟩
    intro z hz
    dsimp only [f]
    rw [d.step z hz, Complex.ofReal_neg]
    ring
  have into : MapsTo f (band 1) (band h) := by
    intro z hz
    have y := v₀ hz
    have e : (f z).im = h - (g z).im := by simp [f]
    exact ⟨e.symm ▸ sub_pos.mpr y.2, e.symm ▸ sub_lt_self h y.1⟩
  have pos : n*w ≤ h := by simpa only [one_mul] using d.width one_pos v₀
  have neg : -(n*w) ≤ h := by simpa only [one_mul] using shift.width one_pos into
  by_contra hn
  have one : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  apply u₀.not_ge
  calc
    w ≤ |w| := le_abs_self _
    _ ≤ |(n:ℝ)| * |w| := le_mul_of_one_le_left (abs_nonneg _) one
    _ = |(n:ℝ)*w| := (abs_mul _ _).symm
    _ ≤ h := abs_le.mpr ⟨neg_le.mp neg, pos⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
