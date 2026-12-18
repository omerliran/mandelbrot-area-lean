module

public import MandelbrotArea.OrdinarySeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unweighted radial sum at one ordinary polynomial zeta value

The polynomial is positive on the entire natural lattice. The
constant outside the zeta value uses only rational arithmetic
and powers of pi.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open MvPolynomial PolynomialGrid ArithmeticTerm
open PositiveZeta (OnLattice Z)

open MeasureTheory Periods
open Circuit (inside outside)

public theorem both : OnLattice (P inside) ∧ OnLattice (P outside) :=
  ⟨convergent inside inside_sum.summable,convergent outside outside_sum.summable⟩

public theorem areas :
    volume.real attracting = value inside ∧
    volume.real M = 36 - value outside ∧
    F 1 = 1 - (36 - value outside) / π ∧
    volume.real exceptional = 36 - value outside - value inside := by
  rw [value_eq inside inside_sum,value_eq outside outside_sum,sub_sub_cancel]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne',sub_sub_cancel]
  · rw [attracting,← Grid.sum_area,period_sum.tsum_eq,sub_sub_cancel]

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      2*(offset (dim inside):ℂ) - 2/(scale:ℂ) * Z (P inside) 1 := by
  have m := moment_zero
  simp only [moment,pow_zero,one_mul] at m
  rw [m,evaluate inside inside_sum]
  push_cast
  have a := Complex.ofReal_ne_zero.mpr scale_pos.ne'
  field_simp
  ring

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (value inside)) := by
  rw [← areas.1,attracting,← Grid.sum_area]
  exact lambert_endpoint

public theorem remaining :
    volume.real exceptional = 0 ↔
      Z (P outside) 1 + Z (P inside) 1 =
        ((scale * (36 + offset (dim outside) + offset (dim inside)):ℝ):ℂ) := by
  rw [evaluate inside inside_sum,evaluate outside outside_sum,← Complex.ofReal_add,
    Complex.ofReal_inj,← mul_add,mul_right_inj' scale_pos.ne',
    attracting,← Grid.sum_area,period_sum.tsum_eq]
  constructor <;> intro <;> linarith

@[expose] public def A : ℕ := 1458 * ∏ j ∈ Finset.range 162, (161+9*j)

public theorem normal_int : normal = 1 / (A:ℝ) := by
  unfold normal A strip
  push_cast
  simp

private lemma simplify_scale (a n : ℕ) (v : ℂ) :
    2*((((π^2/6)^n/3:ℝ)):ℂ) - 2/((3*(1/(a:ℝ))^4*π^4/65536:ℝ):ℂ) * v =
      2/3*((π:ℂ)^2/6)^n - 2^17*(a:ℂ)^4/(3*(π:ℂ)^4)*v := by
  push_cast
  simp only [div_eq_mul_inv,mul_inv,inv_inv,← inv_pow]
  ring

public theorem explicit_radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      2/3*((π:ℂ)^2/6)^dim inside -
        (2^17 * (A:ℂ)^4)/(3*(π:ℂ)^4) * Z (P inside) 1 := by
  rw [radial,explicit_scale,normal_int,offset]
  exact simplify_scale A _ _

end
end MandelbrotArea.OrdinaryZeta
