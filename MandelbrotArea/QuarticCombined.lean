module

public import MandelbrotArea.QuarticPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The three boundary values of a single quartic polynomial

The new polynomial and the earlier quintic yield exactly the same
coefficients, including the multiplicities of rejected assignments.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
open Complex (I)

@[expose] public def A := polynomial (multiplex_term programs)

public theorem degree_A : A.totalDegree ≤ 4 ∧ ∀ x, 0 < evalZ A x :=
  ⟨degree _,positive _⟩

public theorem same (q z : ℂ) : HasSum (term A q) z ↔ HasSum (term P q) z :=
  (series (multiplex_term programs) (room _) q).trans (mass_series q).symm

public theorem radius (q : ℂ) : Summable (term A q) ↔ ‖q‖ ≤ 1/4 := by
  rw [← LatticeTheta.radius]
  exact exists_congr (same q)

public theorem same_value (q : ℂ) (p : ‖q‖ ≤ 1/4) : theta A q = theta P q :=
  ((same _ _).mpr (inside p).hasSum).tsum_eq

public theorem zero_channel :
    HasSum (term A (1/4)) (16 - 4*(volume.real exceptional:ℂ)) :=
  (same _ _).mpr LatticeTheta.at_quarter

public theorem negative_channel :
    HasSum (term A (-1/4)) (F 1:ℂ) :=
  (same _ _).mpr LatticeTheta.at_negative

public theorem imaginary_channel :
    HasSum (term A (I/4)) ((volume.real M:ℂ) - 2*(volume.real attracting:ℂ)*I) :=
  (same _ _).mpr LatticeTheta.at_imaginary

public theorem combined :
    theta A (I/4) =
      (volume.real M:ℂ) + I * ∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w := by
  have h := moment_zero
  simp only [moment,pow_zero,one_mul] at h
  rw [theta,imaginary_channel.tsum_eq,h]
  ring

public theorem null_iff : volume exceptional = 0 ↔ theta A (1/4) = 16 := by
  rw [same_value (1/4) (by norm_num [norm_div]),LatticeTheta.null_iff]

public theorem grid :
    Tendsto gridGap atTop (𝓝 ((16-(theta A (1/4)).re)/4)) := by
  rw [same_value (1/4) (by norm_num [norm_div])]
  exact LatticeTheta.grid

public theorem steep :
    Tendsto (fun x : ℝ ↦ ((theta A (1/4)).re - (theta A ((x:ℂ)/4)).re)/(1-x))
      (𝓝[<] 1) atTop := by
  apply infinite_slope.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x h
  have p : ‖(x:ℂ)/4‖ ≤ 1/4 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.1,Complex.norm_ofNat]
    linarith [h.2]
  simp only [profile,Complex.ofReal_one,same_value _ p,
    same_value (1/4) (by norm_num [norm_div])]

end
end MandelbrotArea.LatticeTheta.Quartic
