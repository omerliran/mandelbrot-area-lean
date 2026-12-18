module

public import MandelbrotArea.RadialSumAliasing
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

/-!
# The two multiplier radii give an area weight in the limit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

/-- Secant of the exponential after passing to a k-fold multiplier. -/
@[expose] public def response (k : ℕ) (x y : ℝ) :=
  (k:ℝ) * (shellRadius k x - shellRadius k y)

public lemma tangent (h : 0 < k) (x y : ℝ) :
    (y-x) * shellRadius k y ≤ response k x y := by
  have p : 0 < (k:ℝ) := by positivity
  have v := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp ((y-x)/k)) (radius_pos k y).le
  have e : Real.exp ((y-x)/k) * shellRadius k y = shellRadius k x := by
    rw [shellRadius,shellRadius,← Real.exp_add]
    congr 1
    ring
  rw [e,add_mul,one_mul,← le_sub_iff_add_le,div_mul_eq_mul_div,div_le_iff₀ p] at v
  exact v.trans_eq (mul_comm _ _)

public lemma squeeze (h : 0 < k) (x y : ℝ) :
    response k x y ≤ (y-x) * shellRadius k x := by
  rw [response]
  linarith only [show (x-y) * shellRadius k x ≤
      (k:ℝ) * (shellRadius k y - shellRadius k x) from tangent h y x]

public lemma response_bounds (h : 0 < k) (l : 0 ≤ x) (v : x ≤ y) :
    response k x y ∈ Icc 0 (y-x) := by
  have a : shellRadius k x ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr l) (by positivity))
  exact ⟨(mul_nonneg (sub_nonneg.mpr v) (radius_pos _ _).le).trans (tangent h x y),
    (squeeze h x y).trans (mul_le_of_le_one_right (sub_nonneg.mpr v) a)⟩

public lemma radius_tends (x : ℝ) : Tendsto (fun k ↦ shellRadius k x) atTop (𝓝 1) := by
  have v := ((tendsto_const_nhds (x:=-x)).div_atTop tendsto_natCast_atTop_atTop).rexp
  rw [Real.exp_zero] at v
  exact v

public theorem response_limit (x y : ℝ) :
    Tendsto (fun k ↦ response k x y) atTop (𝓝 (y-x)) := by
  have b := (radius_tends y).const_mul (y-x)
  have t := (radius_tends x).const_mul (y-x)
  rw [mul_one] at b t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' b t
    ((eventually_gt_atTop 0).mono fun _ h ↦ tangent h _ _)
    ((eventually_gt_atTop 0).mono fun _ h ↦ squeeze h _ _)

public lemma radius_power (k : ℕ) (x : ℝ) (i : ℕ) :
    shellRadius k x^(2*i) = shellRadius k (2*i*x) := by
  rw [shellRadius,shellRadius,← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

@[expose] public def gain (U : ↑components) (x y : ℝ) :=
  (2 * (y-x) / π) * volume.real U.val

@[expose] public def earn (U : ↑components) (x y : ℝ) (k : ℕ) :=
  (k:ℝ) * (diagonal U (shellRadius k x) - diagonal U (shellRadius k y))

@[expose] public def part (U : ↑components) (x y : ℝ) (k i : ℕ) :=
  response k (2*i*x) (2*i*y) * power U i

@[expose] public def full (U : ↑components) (x y : ℝ) (i : ℕ) :=
  (2*i*y - 2*i*x) * power U i

public theorem full_sum (U : ↑components) (x y : ℝ) :
    HasSum (full U x y) (gain U x y) := by
  have d : (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (restrict U hz).symm)
  have p := Real.pi_pos.ne'
  refine ((Collar.area_sum U).mul_left (2*(y-x)/π)).congr_fun ?_
  intro i
  rw [centerTerm,coefficient,d.iteratedDeriv_eq i,full,power,Lauricella.taylor]
  field_simp

public theorem earn_sum (U : ↑components) (a : 0 < x) (v : x ≤ y) (b : 0 < k) :
    HasSum (part U x y k) (earn U x y k) := by
  have h := (diag_exists U (radius_pos k x).le (radius_lt b a)).hasSum
  have j := (diag_exists U (radius_pos k y).le (radius_lt b (a.trans_le v))).hasSum
  refine ((h.sub j).mul_left (k:ℝ)).congr_fun ?_
  intro i
  rw [part,response,radius_power,radius_power]
  ring

public lemma part_bounds (U : ↑components) (a : 0 < x) (v : x ≤ y) (b : 0 < k) (i : ℕ) :
    part U x y k i ∈ Icc 0 (full U x y i) := by
  have t := response_bounds b (show (0:ℝ) ≤ 2*i*x by positivity)
    (mul_le_mul_of_nonneg_left v (by positivity))
  have u : 0 ≤ power U i := sq_nonneg _
  exact ⟨mul_nonneg t.1 u,mul_le_mul_of_nonneg_right t.2 u⟩

public theorem earn_bounds (U : ↑components) (a : 0 < x) (v : x ≤ y) (b : 0 < k) :
    earn U x y k ∈ Icc 0 (gain U x y) := by
  have h := earn_sum U a v b
  exact ⟨h.nonneg (fun i ↦ (part_bounds U a v b i).1),
    hasSum_le (fun i ↦ (part_bounds U a v b i).2) h (full_sum U x y)⟩

public theorem earn_limit (U : ↑components) (a : 0 < x) (v : x ≤ y) :
    Tendsto (earn U x y) atTop (𝓝 (gain U x y)) := by
  have h := full_sum U x y
  have t : Tendsto (fun k ↦ ∑' i, part U x y k i) atTop (𝓝 (∑' i, full U x y i)) := by
    refine tendsto_tsum_of_dominated_convergence h.summable (fun i ↦ ?_) ?_
    · exact (response_limit (2*i*x) (2*i*y)).mul_const (power U i)
    · filter_upwards [eventually_gt_atTop 0] with k b i
      have r := part_bounds U a v b i
      rw [Real.norm_of_nonneg r.1]
      exact r.2
  rw [h.tsum_eq] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with k b
  exact (earn_sum U a v b).tsum_eq

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
