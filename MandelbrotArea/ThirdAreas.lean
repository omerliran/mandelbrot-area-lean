module

public import MandelbrotArea.ThirdSeries
public import MandelbrotArea.ExplicitValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unweighted radial sum from one generating-function value

The polynomial has nonnegative lattice inputs and positive integral
values. It is specified by finite arithmetic programs for the two
kinds of certified area increments.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.CubicTwist
noncomputable section

open OddKernel


open PolynomialGrid ArithmeticTerm Periods MeasureTheory
open Circuit (inside outside)

variable {d : ℕ → ℕ} (D : Data d)

@[expose] public def polynomial := form D.p (.inl 2)

@[expose] public def mass := 108 / π^4 * (pick * phi (polynomial D) root).re

public theorem regular {S : ℝ} (h : HasSum (jump d) S) :
    (∀ x, 1 ≤ evalZ (polynomial D) x) ∧ Summable (coefficient (polynomial D)) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → Summable (mono (polynomial D) z) := by
  have g := absolute (weighted D.spec h).summable
  exact ⟨positive _ _,g,fun _ w ↦ bounded g w⟩

public theorem evaluate {S : ℝ} (h : HasSum (jump d) S) : mass D = S := by
  have u := main (weighted D.spec h) (supported D.spec)
  have t := Real.pi_pos
  rw [mass,polynomial,u]
  field_simp

public theorem both :
    Summable (coefficient (polynomial inside)) ∧ Summable (coefficient (polynomial outside)) :=
  ⟨(regular inside inside_sum).2.1,(regular outside outside_sum).2.1⟩

public theorem areas :
    volume.real attracting = mass inside ∧
    volume.real M = 36 - mass outside ∧
    F 1 = 1 - (36 - mass outside) / π ∧
    volume.real exceptional = 36 - mass outside - mass inside := by
  rw [evaluate inside inside_sum,evaluate outside outside_sum,sub_sub_cancel]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne',sub_sub_cancel]
  · rw [attracting,← Grid.sum_area,period_sum.tsum_eq,sub_sub_cancel]

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      ((-216 / π^4 * (pick * phi (polynomial inside) root).re : ℝ):ℂ) := by
  have m := moment_zero
  simp only [moment,pow_zero,one_mul] at m
  rw [m,areas.1,mass]
  push_cast
  ring

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (mass inside)) := by
  rw [← areas.1,attracting,← Grid.sum_area]
  exact lambert_endpoint

end
end MandelbrotArea.CubicTwist
