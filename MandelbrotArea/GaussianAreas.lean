module

public import MandelbrotArea.GaussianPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Single right-half-plane zeta values

Absolute convergence permits summation in the translation variable.
The two area calculations use exactly the same transformation,
applied to the two explicit integer circuits.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.ShiftZeta
noncomputable section


open PolynomialGrid PositiveZeta

open MvPolynomial
variable {ι : Type} {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

public theorem single [Fintype ι] (h : HasSum (PolynomialGrid.weight p i) S) :
    ((P p i).Z 1).im = PositiveZeta.factor * S := by
  rw [Gaussian.at_one]
  have s := (Complex.hasSum_im (absolute h.summable).hasSum)
  rw [← sections.symm.hasSum_iff] at s
  have t : HasSum (fun x : ι → ℕ ↦ ∑' k,
      (((P p i).term ∘ sections.symm) (x,k)).im) (PositiveZeta.factor*S) := by
    refine (h.mul_left PositiveZeta.factor).congr_fun ?_
    intro x
    simp_rw [section_value,Complex.div_ofReal_im]
    rw [tsum_div_const,(sum _).tsum_eq,PolynomialGrid.weight]
    split_ifs with e
    · simp [damping,e,div_eq_mul_inv]
    · simp
  exact s.tsum_eq.symm.trans (s.summable.tsum_prod.trans t.tsum_eq)

open ArithmeticTerm Periods MeasureTheory
open Circuit (inside outside)

variable {d : ℕ → ℕ}

@[expose] public def poly (m : Data d) := P m.p (.inl 2)
@[expose] public def scalar (m : Data d) : ℝ := PositiveZeta.scale*((poly m).Z 1).im

public theorem evaluate (m : Data d) (h : HasSum (jump d) S) : scalar m = S := by
  rw [scalar,poly,single (weighted m.spec h),← mul_assoc]
  have t : PositiveZeta.scale * PositiveZeta.factor = 1 := by
    have := Real.pi_pos
    have := Real.cosh_pos (π/2)
    unfold PositiveZeta.scale PositiveZeta.factor
    field_simp
  rw [t,one_mul]

public theorem absolute_both :
    Summable (poly inside).term ∧ Summable (poly outside).term :=
  ⟨absolute (weighted inside.spec inside_sum).summable,
    absolute (weighted outside.spec outside_sum).summable⟩

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -16 * (Real.cosh (π/2):ℂ)^2 / (π:ℂ)^2 * (((poly inside).Z 1).im:ℂ) := by
  have m := moment_zero
  simp only [moment,pow_zero,one_mul] at m
  rw [m,← evaluate inside inside_sum,scalar,PositiveZeta.scale]
  push_cast
  ring

public theorem areas :
    volume.real attracting = scalar inside ∧
    volume.real M = 36 - scalar outside ∧
    F 1 = 1 - (36 - scalar outside) / π ∧
    volume.real exceptional = 36 - scalar outside - scalar inside := by
  rw [evaluate inside inside_sum,evaluate outside outside_sum,sub_sub_cancel]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne',sub_sub_cancel]
  · rw [attracting,← Grid.sum_area,period_sum.tsum_eq,sub_sub_cancel]

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (scalar inside)) := by
  rw [← areas.1,attracting,← Grid.sum_area]
  exact lambert_endpoint

end
end MandelbrotArea.ShiftZeta
