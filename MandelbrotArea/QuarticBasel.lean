module

public import MandelbrotArea.QuarticMultiplicity
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A computable allowance for the sum of reciprocal squares
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

@[expose] public def rounding (n : ℕ) := upperPi n ^ 2 / (6 * 4^n) + 1
@[expose] public def adjust (f : ℕ → ℕ) (n : ℕ) := f n - rounding n

@[expose] public def rounding_map : MapsRows rounding := by
  intro L x X
  let C := Pack.const X.len
  let y := upper_map X
  simp only [rounding,sq]
  exact ((y.mul y).div ((C 6).mul (X.pow 4))).add (C 1)

@[expose] public def adjust_map (p : MapsRows f) : MapsRows (adjust f) :=
  fun X ↦ (p X).sub (rounding_map X)

public lemma rounding_bounds (n : ℕ) :
    mass upperPi n ^ 2/6 ≤ mass rounding n ∧
    mass rounding n ≤ mass upperPi n ^ 2/6 + 1/4^n := by
  have y := PureZeta.floors (upperPi n ^ 2) (show 0 < 6*4^n by positivity)
  have e : mass upperPi n ^ 2/6 =
      (((upperPi n ^ 2:ℕ):ℝ) / ((6*4^n:ℕ):ℝ)) / 4^n := by
    rw [mass]
    push_cast
    field_simp
  rw [e,mass,rounding,Nat.cast_add,Nat.cast_one,← add_div]
  exact ⟨div_le_div_of_nonneg_right y.2 (by positivity),
    div_le_div_of_nonneg_right (add_le_add_left y.1 _) (by positivity)⟩

public lemma rounding_limit : Tendsto (mass rounding) atTop (𝓝 (π^2/6)) := by
  have a := (high_limit.pow 2).div_const 6
  have b := a.add unit_zero
  rw [add_zero] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le a b
    (fun n ↦ (rounding_bounds n).1) (fun n ↦ (rounding_bounds n).2)

public lemma rounding_ge (n : ℕ) : π^2/6 ≤ mass rounding n :=
  (div_le_div_of_nonneg_right (pow_le_pow_left₀ Real.pi_pos.le (encloses n).2 2)
    (by norm_num : (0:ℝ) ≤ 6)).trans (rounding_bounds n).1

public lemma adjusted (h : Below f a) (p : π^2/6 < a) : Below (adjust f) (a - π^2/6) := by
  have e (n) (l : mass rounding n ≤ mass f n) :
      mass (adjust f) n = mass f n - mass rounding n := by
    rw [mass,mass,div_le_div_iff_of_pos_right (by positivity)] at l
    rw [mass,adjust,Nat.cast_sub (show rounding n ≤ f n by exact_mod_cast l),sub_div]
    rfl
  refine ⟨(h.limit.sub rounding_limit).congr' ?_,fun n ↦ ?_⟩
  · filter_upwards [rounding_limit.eventually_lt h.limit p] with n u
    exact (e n u.le).symm
  · rcases le_total (mass rounding n) (mass f n) with l|l
    · rw [e n l]
      exact sub_le_sub (h.bound n) (rounding_ge n)
    rw [mass,mass,div_le_div_iff_of_pos_right (by positivity)] at l
    have z : f n ≤ rounding n := by exact_mod_cast l
    rw [mass,adjust,Nat.sub_eq_zero_of_le z,Nat.cast_zero,zero_div]
    exact sub_nonneg.mpr p.le

public lemma basel : HasSum (fun n : ℕ ↦ (1:ℝ)/((n:ℝ)+1)^2) (π^2/6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
