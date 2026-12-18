module

public import MandelbrotArea.DirectPrograms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Direct ordinary zeta values at one

There is no correction term or normalization in these formulas.
Each polynomial is given explicitly by an integer arithmetic program.
The values are at the endpoint of convergence.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section

open ArithmeticTerm MeasureTheory Periods
open PositiveZeta (Z OnLattice)

@[expose] public def radialPolynomial := build programDouble
@[expose] public def interiorPolynomial := build programIn
@[expose] public def escapePolynomial := build programOut
@[expose] public def exteriorPolynomial := build programF

public theorem lattices :
    OnLattice radialPolynomial ∧ OnLattice interiorPolynomial ∧
    OnLattice escapePolynomial ∧ OnLattice exteriorPolynomial :=
  ⟨certified_double.lattice (by linarith [in_lower]) _,
    certified_in.lattice (by linarith [in_lower]) _,
    certified_out.lattice (by linarith [out_lower]) _,
    certified_F.lattice F_lower _⟩

public theorem direct_double :
    Z radialPolynomial 1 = ((2 * volume.real attracting:ℝ):ℂ) :=
  certified_double.eval (by linarith [in_lower]) programDouble

public theorem direct_in :
    Z interiorPolynomial 1 = (volume.real attracting:ℂ) :=
  certified_in.eval (by linarith [in_lower]) programIn

public theorem direct_out :
    Z escapePolynomial 1 = ((36 - volume.real M:ℝ):ℂ) :=
  certified_out.eval (by linarith [out_lower]) programOut

public theorem direct_F :
    F 1 = (Z exteriorPolynomial 1).re := by
  rw [exteriorPolynomial,certified_F.eval F_lower programF,Complex.ofReal_re]

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -Z radialPolynomial 1 := by
  have h := moment_zero
  simp only [moment,pow_zero,one_mul] at h
  rw [h,direct_double,Complex.ofReal_mul,Complex.ofReal_ofNat,neg_mul]

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (Z interiorPolynomial 1).re) := by
  rw [direct_in,Complex.ofReal_re,attracting,← Grid.sum_area]
  exact lambert_endpoint

public theorem interior :
    (∑' q, volume.real (layer q)) = (Z interiorPolynomial 1).re := by
  rw [direct_in,Complex.ofReal_re,Grid.sum_area,attracting]

public theorem area : volume.real M = 36 - (Z escapePolynomial 1).re := by
  rw [direct_out,Complex.ofReal_re,sub_sub_cancel]

public theorem whole : volume.real M = π * (1 - (Z exteriorPolynomial 1).re) := by
  rw [← direct_F,area_endpoint]

public theorem gap : volume.real exceptional =
    36 - (Z escapePolynomial 1).re - (Z interiorPolynomial 1).re := by
  rw [← area,← interior,period_sum.tsum_eq,sub_sub_cancel]

public theorem null_iff : volume exceptional = 0 ↔
    Z escapePolynomial 1 + Z interiorPolynomial 1 = 36 := by
  have e := measure_ne_top_of_subset (show exceptional ⊆ M from sdiff_subset) Interior.finite_M
  have t : volume exceptional = 0 ↔ volume.real exceptional = 0 :=
    (measureReal_eq_zero_iff e).symm
  rw [t,gap,direct_out,direct_in,Complex.ofReal_re,Complex.ofReal_re,← Complex.ofReal_add,
    ← Complex.ofReal_ofNat,Complex.ofReal_inj]
  constructor <;> intro <;> linarith

end
end MandelbrotArea.PureZeta
