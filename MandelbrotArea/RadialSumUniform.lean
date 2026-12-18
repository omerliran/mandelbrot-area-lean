module

public import MandelbrotArea.RadialSumMellin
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
# Uniform recovery of the attracting period tests
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

public lemma families_sum (h : 0 < m) :
    (∑ U ∈ families m, volume.real U.val) = volume.real (test m) := by
  have t : test m = ⋃ U ∈ families m, U.val := by
    ext c
    constructor
    · intro v
      have z : c ∈ ⋃ U : ↑components, U.val := by rw [components_cover]; exact mem_iUnion.mpr ⟨m,v⟩
      obtain ⟨U,e⟩ := mem_iUnion.mp z
      exact mem_iUnion₂.mpr ⟨U,(families_iff h).mpr
        (((test_of_layer (period_spec U e) m).mp v).2),e⟩
    · intro v
      obtain ⟨U,e,j⟩ := mem_iUnion₂.mp v
      exact (test_of_layer (period_spec U j) m).mpr ⟨h,(families_iff h).mp e⟩
  have a : (↑(families m) : Set ↑components).PairwiseDisjoint (fun U ↦ U.val) := by
    intro U _ V _ d
    exact components_disjoint U.property V.property (fun e ↦ d (Subtype.ext e))
  rw [t,measureReal_biUnion_finset a (fun U _ ↦ (component_open U.property).measurableSet)
    (fun U _ ↦ measure_ne_top_of_subset (component_sub U) Interior.finite_M)]

public theorem sum_gain (x y : ℝ) :
    HasSum (fun U ↦ gain U x y) ((2 * (y-x) / π) * volume.real attracting) := by
  have n : (∑' U : ↑components, volume U.val) ≠ ⊤ :=
    component_sum.symm ▸ measure_ne_top_of_subset all_subset Interior.finite_M
  have v : HasSum (fun U : ↑components ↦ volume.real U.val) (volume.real attracting) := by
    rw [measureReal_def,← component_sum,ENNReal.tsum_toReal_eq (fun U ↦
      measure_ne_top_of_subset (component_sub U) Interior.finite_M)]
    exact (ENNReal.summable_toReal n).hasSum
  exact v.mul_left _

open scoped Classical

@[expose] public def miss (U : ↑components) (x y : ℝ) (m : ℕ) :=
  if U ∈ families m then gain U x y - earn U x y (m / period U) else 0

public lemma miss_sum (h : 0 < m) (x y : ℝ) :
    (∑' U, miss U x y m) =
      (2 * (y-x) / π) * volume.real (test m) - (smoothed m x - smoothed m y) := by
  have d (U : ↑components) (e : U ∉ families m) : miss U x y m = 0 := by rw [miss,ite_eq_right e]
  rw [tsum_eq_sum (s:=families m) d]
  rw [← families_sum h,smoothed,smoothed,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro U e
  rw [miss,ite_eq_left e,gain,earn,mul_sub (↑(m / period U):ℝ)]

public lemma misses (U : ↑components) (a : 0 < x) (v : x ≤ y) :
    Tendsto (miss U x y) atTop (𝓝 0) := by
  have t : Tendsto (fun m ↦ m / period U) atTop atTop := by
    refine tendsto_atTop.2 (fun n ↦ ?_)
    filter_upwards [eventually_ge_atTop (n*period U)] with m h
    exact (Nat.le_div_iff_mul_le (period_pos _)).mpr h
  have z := ((earn_limit U a v).comp t).const_sub (gain U x y)
  rw [sub_self] at z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_
    (show Tendsto (fun m ↦ ‖gain U x y - earn U x y (m / period U)‖) atTop (𝓝 0) from
      by simpa only [Function.comp_apply,norm_zero] using z.norm)
  intro m
  rw [sub_zero,miss]
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

public theorem uniform (a : 0 < x) (v : x ≤ y) :
    Tendsto (fun m ↦ (2 * (y-x) / π) * volume.real (test m) -
      (smoothed m x - smoothed m y)) atTop (𝓝 0) := by
  have t : Tendsto (fun m ↦ ∑' U, miss U x y m) atTop (𝓝 (∑' _U : ↑components, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (sum_gain x y).summable
      (fun U ↦ misses U a v) ?_
    filter_upwards [eventually_gt_atTop 0] with m h U
    rw [miss]
    split
    · rename_i e
      have r := earn_bounds U a v (times h e)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr r.2)]
      exact sub_le_self _ r.1
    · rw [norm_zero,gain]
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr v))
        Real.pi_pos.le) measureReal_nonneg
  rw [tsum_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with m h
  exact miss_sum h _ _

public lemma log_min (h : 16 ≤ d) : 2 * Real.log 4 ≤ Real.log d := by
  have v : (16:ℝ) ≤ d := by exact_mod_cast h
  rw [show (2:ℝ)*Real.log 4 = Real.log 16 by
    rw [show (16:ℝ)=4*4 by norm_num,Real.log_mul (by norm_num) (by norm_num),two_mul]]
  exact Real.log_le_log (by norm_num) v

public lemma offset_limit (h : 16 ≤ d) :
    Tendsto (fun m ↦ scatter m d - smoothed m (Real.log d)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ loss_limit
  filter_upwards [eventually_gt_atTop 0] with m b
  rw [sub_zero,Real.norm_eq_abs]
  exact mesh_error b (by omega) (log_min h)

/-- Two fixed integer-polynomial spectra follow all attracting tests, even when
the areas oscillate with the divisor sets of m. -/
public theorem compare (h : 16 ≤ d) (v : d ≤ k) :
    Tendsto (fun m ↦ (scatter m d - scatter m k) -
      (2 * (Real.log k - Real.log d) / π) * volume.real (test m)) atTop (𝓝 0) := by
  have a : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have u := uniform a (Real.log_le_log (by positivity) (show (d:ℝ) ≤ k by exact_mod_cast v))
  have t := ((offset_limit h).sub (offset_limit (h.trans v))).sub u
  rw [sub_zero,sub_zero] at t
  refine t.congr fun m ↦ ?_
  ring

@[expose] public def difference (m : ℕ) := scatter m 16 - scatter m 256

public theorem compare_squares :
    Tendsto (fun m ↦ difference m - (2 * Real.log 16 / π) * volume.real (test m))
      atTop (𝓝 0) := by
  have h := compare (d:=16) le_rfl (k:=256) (by decide)
  have e : Real.log (256:ℕ) - Real.log (16:ℕ) = Real.log 16 := by
    norm_num
    rw [show (256:ℝ)=16*16 by norm_num,Real.log_mul (by norm_num) (by norm_num),add_sub_cancel_right]
  simp_rw [e] at h
  exact h

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
