module

public import MandelbrotArea.SingleSupremum
public import MandelbrotArea.SharpValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The radial sum and Mandelbrot area as sharp bounds of finite expressions of sine depth one
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

open PureZeta Explicit ArithmeticTerm LatticeTheta MeasureTheory Periods

@[expose] public def radial := path programDouble
@[expose] public def exterior := path programF
@[expose] public def both := path (f := fun n ↦ countIn n + countOut n) programUnion

public theorem finite : Expr 1 radial ∧ Expr 1 exterior ∧ Expr 1 both :=
  ⟨syntax_path _,syntax_path _,syntax_path (f := fun n ↦ countIn n + countOut n) programUnion⟩

public theorem radial_sup : (⨆ t, radial t) = 2 * volume.real attracting :=
  sup_eq certified_double double_upper _

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -((⨆ t, radial t : ℝ):ℂ) := by
  have v := moment_zero
  simp only [moment,pow_zero,one_mul] at v
  rw [v,radial_sup]
  push_cast
  ring

public theorem layers : (∑' q, volume.real (layer q)) = (⨆ t, radial t)/2 := by
  rw [radial_sup,attracting,Grid.sum_area]
  ring

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 ((⨆ t, radial t)/2)) := by
  rw [← layers]
  exact lambert_endpoint

public theorem endpoint : F 1 = ⨆ t, exterior t := (sup_eq certified_F F_upper _).symm

public theorem area : volume.real M = π * (1 - ⨆ t, exterior t) := by
  rw [← endpoint,area_endpoint]

public theorem remainder : volume.real exceptional = 36 - ⨆ t, both t := by
  have v : 36-volume.real exceptional < 128 :=
    by linarith [show 0 ≤ volume.real exceptional from measureReal_nonneg]
  rw [both,sup_eq certified_union v,sub_sub_cancel]

public theorem null_iff : volume exceptional = 0 ↔ (⨆ t, both t) = 36 := by
  rw [← measureReal_eq_zero_iff (measure_ne_top_of_subset
    (show exceptional ⊆ M from sdiff_subset) Interior.finite_M),remainder,sub_eq_zero,eq_comm]

end Single

end
end MandelbrotArea.Sharp
