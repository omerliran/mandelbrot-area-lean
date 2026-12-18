module

public import MandelbrotArea.Cycles
public import MandelbrotArea.Obstruction
import Ray.Koebe.DiskArea
import Ray.Multibrot.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A direct split at the endpoint

The main cardioid and the disk of period two are disjoint subsets of M.
Combining their internal areas with the exterior area theorem gives an
identity for the single number F(1). All remaining parameters, including
the boundary, are retained.
-/

open Metric Function Filter Set MeasureTheory
open scoped Real Topology

namespace MandelbrotArea.Interior

noncomputable section

@[expose] public def parameter (u : ℂ) := u/2 - u^2/4
@[expose] public def cardioid := parameter '' ball (0 : ℂ) 1
@[expose] public def bulb := ball (-1 : ℂ) (1/4)
@[expose] public def core := cardioid ∪ bulb
@[expose] public def rest := M \ core

public theorem cardioid_attracts {c : ℂ} (hc : c ∈ cardioid) : ∃ p, Attracts c p 1 := by
  obtain ⟨u, hu, rfl⟩ := hc
  rw [mem_ball, dist_zero_right] at hu
  refine ⟨u/2, by decide, ?_, u, ?_, hu⟩
  · simp only [iterate_one, quad, parameter]
    ring
  · rw [iterate_one]
    convert quad_deriv (parameter u) (u/2) using 1
    ring

public theorem bulb_attracts {c : ℂ} (hc : c ∈ bulb) : ∃ p, Attracts c p 2 := by
  rw [bulb, mem_ball, dist_eq_norm, sub_neg_eq_add] at hc
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-4 * c - 3 : ℂ) (n := 2) (by decide)
  let p := (s-1)/2
  have e : p^2 + p + c + 1 = 0 := by unfold p; linear_combination hs / 4
  have step : quad c p = -1 - p := by rw [quad]; linear_combination e
  have μ : ‖4 * (c+1)‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  refine ⟨p, by decide, ?_, 4*(c+1), ?_, μ⟩
  · change quad c (quad c p) = p
    rw [step, quad]
    linear_combination e
  · change HasDerivAt (quad c ∘ quad c) _ _
    refine ((quad_deriv c (quad c p)).comp p (quad_deriv c p)).congr_deriv ?_
    rw [step]
    linear_combination -4 * e

public theorem cardioid_subset : cardioid ⊆ M := fun _ h ↦ (cardioid_attracts h).choose_spec.mem

public theorem bulb_subset : bulb ⊆ M := fun _ h ↦ (bulb_attracts h).choose_spec.mem

public theorem parameter_inj : InjOn parameter (ball 0 1) := by
  intro u hu v hv huv
  simp only [mem_ball, dist_zero_right] at hu hv
  have h : (u-v)*(2-(u+v)) = 0 := by
    unfold parameter at huv
    linear_combination 4 * huv
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · have a := norm_add_le u v
    rw [← sub_eq_zero.mp h, Complex.norm_two] at a
    linarith

public theorem disjoint_parts : Disjoint cardioid bulb := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hb
  rw [mem_ball, dist_zero_right] at hu
  rw [bulb, mem_ball, dist_eq_norm] at hb
  have h := norm_sub_le (u/2) (u^2/4)
  rw [← parameter, norm_div, norm_div, norm_pow, Complex.norm_two, Complex.norm_ofNat] at h
  have a := norm_le_norm_add_norm_sub (parameter u) (-1)
  rw [norm_neg, norm_one] at a
  nlinarith [norm_nonneg u]

public lemma finite_M : volume M ≠ ⊤ := by
  rw [M_eq_multibrot]
  exact isCompact_multibrot.measure_lt_top.ne

public lemma parameter_analytic : AnalyticOnNhd ℂ parameter (ball 0 1) := by
  intro u _
  exact analyticAt_id.div_const.fun_sub (analyticAt_id.fun_pow 2).div_const

public lemma core_subset : core ⊆ M := union_subset cardioid_subset bulb_subset

public lemma measurable_core : MeasurableSet core :=
  (measurableSet_ball.image_of_continuousOn_injOn parameter_analytic.continuousOn
    parameter_inj).union measurableSet_ball

public theorem bulb_area : volume.real bulb = π/16 := by
  rw [measureReal_def, bulb, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

private lemma first : deriv parameter = fun z ↦ 1/2 - z/2 := by
  ext z : 1
  apply HasDerivAt.deriv
  refine (((hasDerivAt_id' z).div_const 2).fun_sub
    ((hasDerivAt_pow 2 z).div_const 4)).congr_deriv ?_
  push_cast
  ring

private lemma second : iteratedDeriv 2 parameter = fun _ ↦ -(1/2) := by
  rw [show 2 = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, first]
  ext z : 1
  exact (((hasDerivAt_id' z).div_const 2).const_sub (1/2)).deriv

public theorem cardioid_area : volume.real cardioid = 3*π/8 := by
  have h := hasSum_volume_image_ball_one parameter_analytic parameter_inj
    (measure_ne_top_of_subset cardioid_subset finite_M)
  rw [cardioid, ← h.tsum_eq, tsum_eq_sum (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ, second, iteratedDeriv_one, first, Nat.factorial,
      norm_div, Complex.norm_two]
    ring
  · intro n hn
    rw [Finset.mem_range] at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    have e : iteratedDeriv (k+2) parameter 0 = 0 := by
      rw [show k+2 = k+1+1 by rfl, iteratedDeriv_succ', iteratedDeriv_succ',
        ← iteratedDeriv_one (f := parameter), ← iteratedDeriv_succ, second,
        iteratedDeriv_const, ite_eq_right (by omega)]
    simp [e]

public theorem core_area : volume.real core = 7*π/16 := by
  rw [core, measureReal_union disjoint_parts measurableSet_ball
    (measure_ne_top_of_subset cardioid_subset finite_M)
    (measure_ne_top_of_subset bulb_subset finite_M), cardioid_area, bulb_area]
  ring

/-- All boundary area, if positive, is included in the residual. -/
public theorem F_one : F 1 = 9/16 - volume.real rest / π := by
  rw [rest, measureReal_sdiff core_subset measurable_core finite_M, core_area, area_endpoint]
  have h := Real.pi_pos.ne'
  field_simp
  ring

end
end MandelbrotArea.Interior
