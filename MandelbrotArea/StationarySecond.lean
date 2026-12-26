module

public import MandelbrotArea.StationarySample
import Mathlib.Tactic.Ring

/-!
# Residues and the second derivative of the return map

After one turn the transported simple coefficient returns to its
initial label, and the derivative of the iterate is the multiplier.
-/

namespace MandelbrotArea.Periods.Stationary

/-- At each cycle mark, the second derivative of the full return is
the simple coefficient times the common multiplier factor. -/
public theorem second (S : Sample) {i : ℕ} (hi : i < S.p) :
    deriv (deriv S.F) (S.X i) = S.μ * (1 - S.μ) * S.b i := by
  have ne := norm_pos_iff.mp (zero_lt_one.trans S.lo)
  rw [Sample.F,Sample.X,Sample.μ,residue_second S.e ne S.close S.step hi S.p,
    turn S.e S.pos i,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  ring

end MandelbrotArea.Periods.Stationary
