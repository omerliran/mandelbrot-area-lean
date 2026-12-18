module

public import MandelbrotArea.AlternatingSeries
public import MandelbrotArea.ExplicitValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Radial sum from one alternating polynomial zeta value

At the integer argument one the embedding into the complex
numbers is harmless. The value is real and the single prefactor
is rational times a power of pi.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.AlternatingZeta
noncomputable section


open PolynomialGrid ArithmeticTerm Periods MeasureTheory
open Circuit (inside outside)

variable {d : ℕ → ℕ} (D : Data d)

@[expose] public def polynomial := poly D.p (.inl 2)

@[expose] public def value := 6561 / (2*π^6) * (Z (polynomial D) 1).re

public theorem evaluate {S : ℝ} (h : HasSum (jump d) S) :
    Z (polynomial D) 1 = ((scale*S:ℝ):ℂ) := by
  rw [at_one,polynomial,(sum (weighted D.spec h)).tsum_eq]

public theorem value_eq {S : ℝ} (h : HasSum (jump d) S) : value D = S := by
  have p := Real.pi_pos
  rw [value,evaluate D h,Complex.ofReal_re,scale]
  field_simp

public theorem both : Regular (polynomial inside) ∧ Regular (polynomial outside) :=
  ⟨valid (weighted inside.spec inside_sum).summable,
    valid (weighted outside.spec outside_sum).summable⟩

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
      -6561 / (π:ℂ)^6 * Z (polynomial inside) 1 := by
  have m := moment_zero
  simp only [moment,pow_zero,one_mul] at m
  rw [m,evaluate inside inside_sum,scale]
  push_cast
  have a := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (value inside)) := by
  rw [← areas.1,attracting,← Grid.sum_area]
  exact lambert_endpoint

public theorem remaining :
    volume.real exceptional = 0 ↔
      Z (polynomial outside) 1 + Z (polynomial inside) 1 = (36*scale:ℝ) := by
  rw [evaluate inside inside_sum,evaluate outside outside_sum,← Complex.ofReal_add,
    Complex.ofReal_inj,← mul_add]
  have p : 0 < scale := by unfold scale; positivity
  rw [mul_comm (36:ℝ),mul_right_inj' p.ne',attracting,← Grid.sum_area,period_sum.tsum_eq]
  constructor <;> intro <;> linarith

end
end MandelbrotArea.AlternatingZeta
