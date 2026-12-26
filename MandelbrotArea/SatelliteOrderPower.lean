module

public import MandelbrotArea.SatelliteOrderBasic
import Mathlib.Tactic.Ring

/-!
# Common return of a periodic point and its landing ray
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Julia Envelope Fan

variable {c x : ℂ} {d h q : ℕ} {W : ℕ → ℂ}

/-- After the full cycle of landing angles, both the point and its first ray return. -/
public theorem angle_return (b : Packing.State d h W c x) :
    (quad c)^[d*h] x = x ∧ W 0^(2^(d*h):ℕ) = W 0 := by
  constructor
  · rw [iterate_mul]
    exact iterate_fixed (show (quad c)^[d] x = x from b.fixed) h
  have step (i : ℕ) : W 0^(2^(d*i):ℕ) = W i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,pow_add,pow_mul (W 0),ih,b.step]
  exact (step h).trans b.last

/-- Every divisor of the common return time satisfies the radial packing bound. -/
public theorem radial_bound (b : Packing.State d h W c x) (v : q ∣ d*h) :
    (q : ℝ) * Real.log ‖mulAt c x d‖ ≤ 256 * Packing.rate * (d:ℝ)^2 := by
  have le : (q : ℝ) ≤ (d : ℝ) * h := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos b.positive b.pos) v
  calc
    _ ≤ (d : ℝ) * h * Real.log ‖mulAt c x d‖ :=
      mul_le_mul_of_nonneg_right le (Real.log_pos b.repelling).le
    _ = (d : ℝ) * (h * Real.log ‖mulAt c x d‖) := mul_assoc _ _ _
    _ ≤ (d : ℝ) * (Packing.width d * Packing.rate) :=
      mul_le_mul_of_nonneg_left b.radial (Nat.cast_nonneg _)
    _ = _ := by rw [Packing.width,Nat.cast_mul,Nat.cast_ofNat]; ring

end
end MandelbrotArea.Periods.Renorm.Coverage
