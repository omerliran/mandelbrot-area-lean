module

public import MandelbrotArea.PolynomialZeta
public import MandelbrotArea.ExplicitValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Area and the zeroth radial moment as polynomial zeta values

The two integer polynomials use identical variables. Neither has
a real zero anywhere on the nonnegative orthant.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section


open PolynomialGrid ArithmeticTerm MeasureTheory Periods
open Circuit (inside outside)
open Form (straight shifted)

variable {d : ℕ → ℕ} (D : Data d)

@[expose] public def A := straight.poly D.p (.inl 2)
@[expose] public def B := shifted.poly D.p (.inl 2)

@[expose] public def delta := Z (A D) 1 - 2*Z (B D) 1
@[expose] public def scale : ℝ := 8 * Real.cosh (π/2)^2 / π^2
@[expose] public def scalar := scale * (delta D).re

public theorem valid (h : Summable (jump d)) :
    Admissible (A D) ∧ Admissible (B D) :=
  ⟨straight.valid (weighted D.spec h.hasSum).summable,
    shifted.valid (weighted D.spec h.hasSum).summable⟩

public theorem evaluation {S : ℝ} (h : HasSum (jump d) S) :
    (scale:ℂ) * delta D = (S:ℂ) := by
  rw [delta,A,B,at_one,at_one,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,difference (weighted D.spec h),← Complex.ofReal_mul]
  have hπ := Real.pi_pos
  have hc := Real.cosh_pos (π/2)
  rw [scale,factor]
  field_simp

public theorem scalar_eq {S : ℝ} (h : HasSum (jump d) S) :
    scalar D = S := by simpa [scalar] using congrArg Complex.re (evaluation D h)

public theorem admissible : Admissible (A inside) ∧ Admissible (B inside) ∧
    Admissible (A outside) ∧ Admissible (B outside) :=
  ⟨(valid inside inside_sum.summable).1,(valid inside inside_sum.summable).2,
    valid outside outside_sum.summable⟩

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -16 * (Real.cosh (π/2):ℂ)^2 / (π:ℂ)^2 * (Z (A inside) 1 - 2*Z (B inside) 1) := by
  have m := moment_zero
  simp only [moment,pow_zero,one_mul] at m
  rw [m,← evaluation inside inside_sum,delta,scale]
  push_cast
  ring

public theorem areas :
    volume.real attracting = scalar inside ∧
    volume.real M = 36 - scalar outside ∧
    F 1 = 1 - (36 - scalar outside) / π ∧
    volume.real exceptional = 36 - scalar outside - scalar inside := by
  rw [scalar_eq inside inside_sum,scalar_eq outside outside_sum,sub_sub_cancel]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne',sub_sub_cancel]
  · rw [attracting,← Grid.sum_area,period_sum.tsum_eq,sub_sub_cancel]

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (scalar inside)) := by
  rw [← areas.1,attracting,← Grid.sum_area]
  exact lambert_endpoint

public theorem residual :
    volume.real exceptional = 0 ↔ delta outside + delta inside = (36:ℂ) * factor := by
  have e := congrArg (fun u : ℂ ↦ u * (factor:ℂ)) (evaluation inside inside_sum)
  have f := congrArg (fun u : ℂ ↦ u * (factor:ℂ)) (evaluation outside outside_sum)
  have hπ := Real.pi_pos
  have hc := Real.cosh_pos (π/2)
  have gf : (scale:ℂ) * factor = 1 := by
    rw [← Complex.ofReal_mul,scale,factor]
    field_simp
    exact Complex.ofReal_one
  have nf := right_ne_zero_of_mul_eq_one gf
  rw [mul_right_comm,gf,one_mul] at e f
  rw [e,f,← add_mul,mul_left_inj' nf,← Complex.ofReal_add,← Complex.ofReal_ofNat,
    Complex.ofReal_inj,areas.2.2.2,scalar_eq inside inside_sum,scalar_eq outside outside_sum]
  constructor <;> intro k <;> linarith

end
end MandelbrotArea.PositiveZeta
