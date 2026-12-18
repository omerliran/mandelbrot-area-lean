module

public import MandelbrotArea.HornQuotient
public import MandelbrotArea.Moments
public import MandelbrotArea.Lambert
public import MandelbrotArea.Obstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unweighted radial sum at one Horn argument

The polynomial data are characterized by the integer graph with a
single witness. All choices give the same value. No measure or radial
limit occurs in this specification of the polynomial.
-/

open Filter Function OAI.SingleFold OAI.SingleFold.Compiler
open scoped Topology Real

namespace MandelbrotArea.PolynomialGrid
noncomputable section

open MeasureTheory ArithmeticTerm Periods

/-- A finite polynomial coding an integer sequence. -/
public structure Data (d : ℕ → ℕ) where
  m : ℕ
  p : MvPolynomial (Fin 3 ⊕ Fin m) ℤ
  spec : Codes p d

public theorem available {d : ℕ → ℕ} (h : Formula d) : Nonempty (Data d) := by
  obtain ⟨m,p,c⟩ := exists_code h
  exact ⟨⟨m,p,c⟩⟩

variable {d : ℕ → ℕ}

@[expose] public def Data.Q (D : Data d) := denominatorPoly D.p (.inl 2)

public theorem Data.evaluation (D : Data d) {S : ℝ} (a : HasSum (jump d) S) :
    Regular D.Q ∧ corner D.Q = S := corner_eq (weighted D.spec a)

public theorem Data.unique (D D' : Data d) (a : Summable (jump d)) :
    H D.Q 1 = H D'.Q 1 := by
  unfold Data.Q
  rw [H_one,H_one,(polynomial_sum _ _ (weighted D.spec a.hasSum)).tsum_eq,
    (polynomial_sum _ _ (weighted D'.spec a.hasSum)).tsum_eq]

/-- These choices require no equality about Mandelbrot area. -/
public def inner : Data gainInside := (available gain_inside.eliminate).some
public def outer : Data gainOutside := (available gain_outside.eliminate).some

public theorem total (D : Data gainInside) :
    Regular D.Q ∧ volume.real attracting = corner D.Q :=
  (D.evaluation inside_sum).imp_right Eq.symm

public theorem unweighted (D : Data gainInside) :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -16 / (π:ℂ)^2 * H D.Q 1 := by
  have a := moment_zero
  simp only [moment,pow_zero,one_mul] at a
  rw [a,(total D).2,corner,H_one,Complex.ofReal_re]
  push_cast
  ring

public theorem lambert_value (D : Data gainInside) :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (corner D.Q)) := by
  rw [← (total D).2,attracting,← Grid.sum_area]
  exact lambert_endpoint

public theorem whole (D : Data gainOutside) :
    Regular D.Q ∧ volume.real M = 36 - corner D.Q := by
  obtain ⟨r,h⟩ := D.evaluation outside_sum
  exact ⟨r,by rw [h,sub_sub_cancel]⟩

public theorem endpoint (D : Data gainOutside) :
    F 1 = 1 - (36 - corner D.Q) / π := by
  rw [← (whole D).2,area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne',sub_sub_cancel]

public theorem gap (D : Data gainInside) (G : Data gainOutside) :
    volume.real exceptional = 36 - corner G.Q - corner D.Q := by
  rw [← (whole G).2,← (total D).2,attracting,← Grid.sum_area,period_sum.tsum_eq,sub_sub_cancel]

public theorem special_values :
    Regular inner.Q ∧ Regular outer.Q ∧
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -16 / (π:ℂ)^2 * H inner.Q 1 ∧
      volume.real M = 36 - corner outer.Q ∧
      F 1 = 1 - (36 - corner outer.Q) / π ∧
      volume.real exceptional = 36 - corner outer.Q - corner inner.Q :=
  ⟨(total inner).1,(whole outer).1,unweighted inner,(whole outer).2,
    endpoint outer,gap inner outer⟩

end
end MandelbrotArea.PolynomialGrid
