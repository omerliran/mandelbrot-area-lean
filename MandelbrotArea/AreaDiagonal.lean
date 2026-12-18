module

public import MandelbrotArea.DiagonalConjugate
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Area of every component from a rational function in six variables

All six exponents are equal. The two triples of variables are
independent, so the diagonal of the product multiplies coefficients.
The evaluation at one is inside the disk of convergence.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

open Periods MeasureTheory
open scoped ComplexConjugate

public abbrev Six := ℂ → ℂ → ℂ → Triple

@[expose] public def product (F G : Triple) (x y u z s w : ℂ) :=
  F x y u * G z s w

@[expose] public def six (H : Six) (n : ℕ) :=
  diagonal (fun x y u ↦ diagonal (H x y u) n) n

@[expose] public def tensor (a : ↑centers) :=
  product (derivativeAt a) (reflect (valueAt a))

@[expose] public def value (H : Six) := ∑' n : ℕ, six H n

public theorem six_product {F G : Triple} (h : IsRat F) (k : IsRat G) (n : ℕ) :
    six (product F G) n = diagonal F n * diagonal G n := by
  unfold six product
  simp_rw [scale3 k]
  rw [show (fun x y u ↦ F x y u * diagonal G n) =
    (fun x y u ↦ diagonal G n * F x y u) by funext; exact mul_comm _ _,scale3 h,mul_comm]

public theorem rational_tensor (a : ↑centers) :
    ∃ F G, IsRat F ∧ IsRat G ∧ tensor a = product F G :=
  ⟨_,_,(both_rational a).1,(both_rational a).2.reflection,rfl⟩

public theorem six_eq (a : ↑centers) (n : ℕ) :
    six (tensor a) n = ((n+1:ℂ)) * (‖coefficient a (n+1)‖:ℂ)^2 := by
  obtain ⟨h,t⟩ := both_rational a
  rw [tensor,six_product h t.reflection,reflected t,(coefficient_pair a n).1,
    (coefficient_pair a n).2,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  rfl

public theorem six_area (a : ↑centers) (n : ℕ) :
    (π : ℂ)*six (tensor a) n = centerTerm a (n+1) := by
  rw [six_eq,centerTerm]
  push_cast
  ring

public theorem component_series (a : ↑centers) :
    HasSum (six (tensor a)) ((volume.real (componentOf a).val:ℂ)/π) := by
  have j := (hasSum_nat_add_iff' 1).mpr (center_hasSum a)
  rw [Finset.sum_range_one,show centerTerm a 0 = 0 by simp [centerTerm],sub_zero] at j
  apply ((Complex.hasSum_ofReal.mpr j).div_const (π:ℂ)).congr_fun
  intro n
  rw [← six_area,mul_div_cancel_left₀ _ (show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_pos.ne')]

public theorem component (a : ↑centers) :
    (volume.real (componentOf a).val:ℂ) = π*value (tensor a) := by
  rw [value,(component_series a).tsum_eq,
    mul_div_cancel₀ _ (show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_pos.ne')]

public theorem geometric (U : ↑components) {r : ℝ} (h : Collar U r) (n : ℕ) :
    ‖six (tensor (central U)) n‖ ≤ 36/r*((1+r)⁻¹)^(n+1) := by
  have v := congrArg norm (six_area (central U) n)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_real,Real.norm_of_nonneg (by unfold centerTerm; positivity)] at v
  apply le_of_mul_le_mul_left _ Real.pi_pos
  rw [v]
  exact (h.term (n+1)).trans_eq (by ring)

public theorem converges (a : ↑centers) : ∃ r : ℝ, 1 < r ∧
    Summable (fun n : ℕ ↦ ‖six (tensor a) n‖ * r^n) := by
  let U := componentOf a
  have s := Collar.spec U
  let d := Collar.width U
  have p : 0 < d := s.pos
  let r := 1+d/2
  have v : 0 ≤ r := by unfold r; positivity
  have z : (1+d)⁻¹*r < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity)]
    unfold r
    linarith
  refine ⟨r,by unfold r; linarith,?_⟩
  apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _
    ((summable_geometric_of_lt_one (by positivity) z).mul_left (36/d*(1+d)⁻¹))
  intro n
  have y := geometric U s n
  rw [show central U = a from center_bijection.injective (central_spec U)] at y
  refine (mul_le_mul_of_nonneg_right y (pow_nonneg v n)).trans_eq ?_
  change 36/d*((1+d)⁻¹)^(n+1)*r^n = _
  ring

end
end MandelbrotArea.Diagonal
