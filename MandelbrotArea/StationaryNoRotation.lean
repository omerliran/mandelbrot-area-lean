module

public import MandelbrotArea.StationaryPeriods
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-!
# The product identity prevents rotational limits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {v q : ℂ → ℂ}

/-- An isometry fixing one of the marked points must act trivially.
This follows from uniqueness of the limiting slope at that mark. -/
public theorem Track.free (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    {k : ι → ℕ} {a b z : ℂ} (t : Track A (U : Filter ι) k a b)
    (m : z ∈ E A U) (fix : a+b*z = z) : b = 1 := by
  obtain ⟨j,d,r⟩ := orbit mu m
  obtain ⟨i,h⟩ := t.compose mu r
  rw [fix] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [r.unit mu]; exact one_ne_zero))
    ((h.unique r).2.trans (one_mul d).symm)

/-- The product identity excludes every rotation, since its center
would be a zero of the equivariant vector field. -/
public theorem product_translations
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (eq : ∀ {k : ι → ℕ} {a b : ℂ}, Track A (U : Filter ι) k a b →
      ∀ x : ℂ, v (a+b*x) = b*v x)
    (prod : ∀ x ∈ (E A U)ᶜ, (v x)^2 * q x = 1) :
    Translations A U := by
  intro k a b t
  by_contra n
  have d := sub_ne_zero.mpr (Ne.symm n)
  let z := a / (1-b)
  have fix : a+b*z = z := by
    have q : z*(1-b) = a := div_mul_cancel₀ _ d
    linear_combination -q
  have mem : z ∉ E A U := fun m ↦ n (t.free mu m fix)
  have e := eq t z
  rw [fix] at e
  have zero : v z = 0 := (mul_eq_zero.mp (show (1-b)*v z = 0 by
    rw [sub_mul,one_mul,sub_eq_zero]; exact e)).resolve_left d
  have f := prod z mem
  rw [zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at f
  exact zero_ne_one f

end Focus

end
end MandelbrotArea.Periods.Stationary
