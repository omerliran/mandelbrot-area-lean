module

public import MandelbrotArea.RadialSumDeformEdge
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A finite expression and the exact scale of the first surviving positive moment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

public lemma scale_power (t : 0 < q) : scaleAt q ^ q = ((q:ℂ)⁻¹)^4 := by
  have h : scaleAt q = (‖scaleAt q‖:ℂ) := by
    rw [scaleAt,argument_one,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  rw [h,← Complex.ofReal_pow,scale_decay t]
  push_cast
  rfl

public lemma count_square (t : q.Prime) :
    2*((Arithmetic.count q:ℂ)^2-1) = ((1/2:ℂ)-2/2^q)*4^q := by
  have u : 2*(1+(Arithmetic.count q:ℂ)) = (2:ℂ)^q := by
    exact_mod_cast (show 2*(1+Arithmetic.count q) = 2^q by
      rw [count_prime t,← pow_succ',Nat.sub_add_cancel t.pos])
  have y : (4:ℂ)^q = ((2:ℂ)^q)^2 := by rw [pow_right_comm]; norm_num
  rw [y]
  have b : (2:ℂ)^q ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  rw [← u]
  ring

@[expose] public def scaled (q : ℕ) :=
  (π:ℂ)/30 * q^3 * 4^q * test q (·^(q-1))

@[expose] public def remainder (q : ℕ) : ℝ :=
  (1 + (1/2-2/2^q)/q^2) / (q^2+1)

public theorem scaled_eq (t : q.Prime) (h : Odd q) :
    scaled q = -1 + (remainder q:ℂ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne_zero
  rw [Nat.succ_eq_add_one] at t h ⊢
  rw [scaled,Nat.add_sub_cancel,test_edge t h,count_square t,
    mul_comm (2:ℕ) (j+1),pow_mul,div_pow,scale_power t.pos,Rotation.scale,
    weight_prime t,localFactor,remainder]
  have b : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have u : (↑(j+1):ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have l : 1+1/((↑(j+1):ℂ)^2) ≠ 0 := by
    simpa only [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_natCast] using Complex.ofReal_ne_zero.mpr
      (show 1+1/((↑(j+1):ℝ)^2) ≠ 0 by positivity)
  have v : (↑(j+1):ℂ)^2 + 1 ≠ 0 := by
    exact_mod_cast (show (↑(j+1):ℝ)^2+1 ≠ 0 by positivity)
  simp only [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_sub,Complex.ofReal_ofNat,
    ← Nat.cast_succ]
  field_simp
  ring

public theorem remainder_bounds (t : 2 ≤ q) : 0 < remainder q ∧ remainder q < ((q:ℝ)⁻¹)^2 := by
  have a : (2:ℝ)^2 ≤ 2^q := pow_le_pow_right₀ (by norm_num) t
  have b : 0 ≤ 1/2-2/(2:ℝ)^q := sub_nonneg.mpr
    ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have h : 1/2-2/(2:ℝ)^q < 1 := by linarith [show 0 < 2/(2:ℝ)^q by positivity]
  have d : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [remainder,inv_pow,← one_div]
  constructor
  · positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity),add_mul,div_mul_cancel₀ _
    (pow_ne_zero _ d.ne')]
  linarith

public theorem scaled_error (t : q.Prime) (h : Odd q) :
    ‖scaled q + 1‖ < ((q:ℝ)⁻¹)^2 := by
  rw [scaled_eq t h,add_comm (-1:ℂ),add_assoc,neg_add_cancel,add_zero,Complex.norm_real,
    Real.norm_of_nonneg (remainder_bounds t.two_le).1.le]
  exact (remainder_bounds t.two_le).2

public theorem edge_nonzero (t : q.Prime) (h : Odd q) : test q (·^(q-1)) ≠ 0 := by
  intro y
  have l := scaled_error t h
  rw [scaled,y,mul_zero,zero_add,norm_one] at l
  exact l.not_ge (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast t.pos)))

public theorem scaled_limit : Tendsto (fun n ↦ scaled (prime n)) atTop (𝓝 (-1)) := by
  have h : Tendsto (fun n ↦ ((prime n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp prime_tendsto)
  have u := h.pow 2
  rw [zero_pow (by decide : 2≠0)] at u
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [prime_tendsto.eventually (eventually_gt_atTop 2)] with n e
  rw [sub_neg_eq_add]
  exact (scaled_error (is_prime n) ((is_prime n).odd_of_ne_two e.ne')).le

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
