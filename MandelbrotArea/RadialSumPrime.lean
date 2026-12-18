module

public import MandelbrotArea.RadialSumPairing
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

/-!
# A closed prime-period formula for the incoming velocities
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

public theorem cardioid (e : period U = 1) (h : ‖z‖ = 1) :
    extended U =ᶠ[𝓝 z] Interior.parameter := by
  have b := Collar.spec U
  have p : z ∈ ball (0:ℂ) (1+Collar.width U) :=
    mem_ball_zero_iff.mpr (h.trans_lt (lt_add_of_pos_right _ b.pos))
  filter_upwards [isOpen_ball.eventually_mem p] with w i
  obtain ⟨y,d⟩ := b.equation w (ball_subset_closedBall i)
  simp only [e,Nat.sub_self,cycleSystem,orbit,Prod.mk.injEq,quad,mul_one] at d
  unfold Interior.parameter
  rw [← d.2] at *
  linear_combination d.1

public theorem cardioid_flux (e : period U = 1) (h : ‖z‖ = 1) :
    flux (extended U) z = ((π:ℂ) / 8) * (3 - 2*z - conj z) := by
  have d : HasDerivAt Interior.parameter (1/2-z/2) z := by
    refine (((hasDerivAt_id' z).div_const 2).fun_sub
      ((hasDerivAt_pow 2 z).div_const 4)).congr_deriv ?_
    push_cast
    ring
  have p : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h];simp
  rw [flux,(cardioid e h).deriv_eq,d.deriv,(cardioid e h).eq_of_nhds,Interior.parameter]
  simp only [map_sub,map_div₀,map_ofNat,map_pow]
  linear_combination ((π:ℂ)/8 * (z*conj z + 3 - 2*z - conj z)) * p

public lemma rotor_sum (h : 1 < q) : (∑ k ∈ Finset.range q, rotor q ^ k) = 0 := by
  have t := primitive (zero_lt_one.trans h)
  have d : rotor q ≠ 1 := by
    intro e
    have i := (t.pow_eq_one_iff_dvd 1).mp (by rw [pow_one,e])
    exact h.not_ge (Nat.le_of_dvd one_pos i)
  rw [geom_sum_eq d,t.pow_eq_one,sub_self,zero_div]

public theorem sample_cardioid (e : period U = 1) (h : 1 < q) :
    sample U q = 3*(π:ℂ)/8 := by
  have p := zero_lt_one.trans h
  have u : (q:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [exact_sample U p,average]
  simp_rw [fun k ↦ cardioid_flux e (unit p k)]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← map_sum,rotor_sum h,map_zero,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
  field_simp
  ring

public lemma block_one (h : 1 < q) :
    (∑ U ∈ Collar.block 1, sample U q) = 3*(π:ℂ)/8 := by
  have b : (∑ U ∈ Collar.block 1, sample U q) =
      ∑ U ∈ Collar.block 1, (volume.real U.val:ℂ) := by
    refine Finset.sum_congr rfl fun U u ↦ ?_
    apply tendsto_nhds_unique _ (sample_limit U)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 1] with n l
    exact (sample_cardioid (Collar.mem_block.mp u) h).trans
      (sample_cardioid (Collar.mem_block.mp u) l).symm
  rw [b,← Complex.ofReal_sum,← Collar.area_block,area,layer_one,Interior.cardioid_area]
  push_cast
  rfl

public lemma sample_one (U : ↑components) : sample U 1 = rootFlux U := by
  rw [exact_sample U one_pos,average,Finset.sum_range_one,pow_zero,Nat.cast_one,div_one]
  simp [flux,rootFlux]

public theorem prime (h : q.Prime) :
    (∑ U ∈ Collar.block q, rootFlux U) = -(3 * (π:ℂ) / 8) / q := by
  have t := sample_cancellation h.pos
  rw [h.divisors,Finset.sum_insert (by simpa using h.ne_one.symm),Finset.sum_singleton,
    Nat.div_one,Nat.div_self h.pos,Nat.cast_one,one_mul,block_one h.one_lt] at t
  simp_rw [sample_one] at t
  rw [eq_div_iff (by exact_mod_cast h.ne_zero : (q:ℂ) ≠ 0),mul_comm]
  exact eq_neg_of_add_eq_zero_right t

end
end MandelbrotArea.Periods.RadialSum
