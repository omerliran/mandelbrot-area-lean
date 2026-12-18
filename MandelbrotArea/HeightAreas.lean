module

public import MandelbrotArea.HeightSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unweighted radial total at (1, -1)

Every term of this single zeta value is positive. The only subtraction
in the expression is the dimension-dependent elementary correction.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.HeightZeta
noncomputable section

open PositiveZeta PolynomialGrid


open ArithmeticTerm Periods MeasureTheory
open Circuit (inside outside)

variable {d : ℕ → ℕ} (D : Data d)

@[expose] public def first := P D.p (.inl 2)
@[expose] public def second := Q D.p (.inl 2)
@[expose] public def dim := Fintype.card (Fin 3 ⊕ Fin D.m)
@[expose] public def difference := Z₂ (first D) (second D) 1 (-1) - (correction (dim D):ℂ)
@[expose] public def value := PositiveZeta.scale * (difference D).re

public theorem evaluation {S : ℝ} (h : HasSum (jump d) S) :
    (PositiveZeta.scale:ℂ) * difference D = (S:ℂ) := by
  rw [difference,first,second,dim,at_pair,(corrected _ _ (weighted D.spec h)).tsum_eq,
    ← Complex.ofReal_sub,add_sub_cancel_left,← Complex.ofReal_mul,← mul_assoc]
  have gf : PositiveZeta.scale * PositiveZeta.factor = 1 := by
    have hπ := Real.pi_pos
    have hc := Real.cosh_pos (π/2)
    rw [PositiveZeta.scale,PositiveZeta.factor]
    field_simp
  rw [gf,one_mul]

public theorem value_eq {S : ℝ} (h : HasSum (jump d) S) : value D = S := by
  simpa [value] using congrArg Complex.re (evaluation D h)

public theorem admissible :
    Good (first inside) (second inside) ∧ Good (first outside) (second outside) :=
  ⟨good (weighted inside.spec inside_sum),good (weighted outside.spec outside_sum)⟩

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -16 * (Real.cosh (π/2):ℂ)^2 / (π:ℂ)^2 *
      (Z₂ (first inside) (second inside) 1 (-1) - correction (dim inside)) := by
  have m := moment_zero
  simp only [moment,pow_zero,one_mul] at m
  rw [m,← evaluation inside inside_sum,difference,PositiveZeta.scale]
  push_cast
  ring

public theorem areas :
    volume.real attracting = value inside ∧
    volume.real M = 36 - value outside ∧
    F 1 = 1 - (36 - value outside) / π ∧
    volume.real exceptional = 36 - value outside - value inside := by
  rw [value_eq inside inside_sum,value_eq outside outside_sum,sub_sub_cancel]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne',sub_sub_cancel]
  · rw [attracting,← Grid.sum_area,period_sum.tsum_eq,sub_sub_cancel]

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (value inside)) := by
  rw [← areas.1,attracting,← Grid.sum_area]
  exact lambert_endpoint

end
end MandelbrotArea.HeightZeta
