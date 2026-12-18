module

public import MandelbrotArea.OptimalMass
public import MandelbrotArea.DerivativeLemniscates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unweighted radial sum and larger derivative sublevel sets
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Optimal

open Real
variable {x y t b u v s r R : ℝ} {c : ℂ} {n i j m : ℕ}

open Expansion Julia Envelope Recurrence MeasureTheory

@[expose] public def sublevel (t : ℝ) (n : ℕ) : Set ℂ :=
  {c | ((n:ℝ)+1)^t * ‖dyn c n‖ < 1}

public lemma sublevel_open (t : ℝ) (n : ℕ) : IsOpen (sublevel t n) :=
  isOpen_lt (continuous_const.mul (dyn_cont n).norm) continuous_const

public lemma detects (e : exponent ≤ t) (h : c ∈ sublevel t n) :
    ∃ p ≤ n, c ∈ test p := by
  by_contra! u
  have v : NoShort c n := u
  exact (show ((n:ℝ)+1)^t * ‖dyn c n‖ < 1 from h).not_ge
    ((bound v).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by simp) e) (norm_nonneg _)))

public theorem sublevel_sub (e : exponent ≤ t) (n : ℕ) : sublevel t n ⊆ attracting := by
  intro c d
  obtain ⟨p,_,a⟩ := detects e d
  exact mem_iUnion.mpr ⟨p,a⟩

public lemma contains (b : t ≤ m) (n : ℕ) : lemniscate m n ⊆ sublevel t n := by
  intro c d
  have r := Real.rpow_le_rpow_of_exponent_le (by simp : (1:ℝ) ≤ n+1) b
  rw [Real.rpow_natCast] at r
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right r (norm_nonneg _)) d

public theorem eventually_mem (t : ℝ) (h : c ∈ attracting) :
    ∀ᶠ n in atTop, c ∈ sublevel t n := by
  obtain ⟨m,v⟩ := exists_nat_gt t
  exact (detects_eventually h m).mono fun n d ↦ contains v.le n d

public theorem sublevel_area (e : exponent ≤ t) :
    Tendsto (fun n ↦ volume.real (sublevel t n)) atTop (𝓝 (volume.real attracting)) := by
  obtain ⟨m,v⟩ := exists_nat_gt (max t 3)
  have j : 3 ≤ m := by exact_mod_cast (le_max_right _ _).trans v.le
  have k := measure_ne_top_of_subset all_subset Interior.finite_M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (lemniscate_area j) tendsto_const_nhds
    (fun n ↦ measureReal_mono (contains ((le_max_left _ _).trans v.le) n)
      (measure_ne_top_of_subset (sublevel_sub e n) k))
    (fun n ↦ measureReal_mono (sublevel_sub e n) k)

public theorem radial (e : exponent ≤ t) :
    Tendsto (fun n ↦ -2 * (volume.real (sublevel t n) : ℂ)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  have a := moment_zero
  simp only [moment,pow_zero,one_mul] at a
  rw [a]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (sublevel_area e)).const_mul _

/-- A rational threshold with no rounding anywhere in the exponent. -/
@[expose] public def dyadic (m : ℕ) : Set ℂ :=
  {c | 27^m * ‖dyn c (2^m-1)‖ < 4^m}

public theorem dyadic_eq (m : ℕ) : dyadic m = sublevel exponent (2^m-1) := by
  have h : ((2^m-1:ℕ):ℝ)+1 = (2:ℝ)^m := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ 2^m by exact one_le_pow₀ (by decide))
  ext c
  simp only [dyadic,sublevel,mem_ofPred_eq,h]
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (m:ℝ),
    Real.rpow_mul_natCast (by norm_num),at_two,div_pow,div_mul_eq_mul_div,
    div_lt_one (by positivity)]

public theorem dyadic_time : Tendsto (fun m : ℕ ↦ 2^m-1 : ℕ → ℕ) atTop atTop := by
  exact tendsto_atTop_mono (f:=id) (fun m ↦ by simpa only [id_eq] using
    (show m ≤ 2^m-1 by have := Nat.lt_two_pow_self (n:=m);omega))
    tendsto_id

public theorem dyadic_iff :
    c ∈ attracting ↔ ∃ m, c ∈ dyadic m := by
  simp only [dyadic_eq]
  exact ⟨fun h ↦ (dyadic_time.eventually (eventually_mem _ h)).exists,
    fun ⟨m,d⟩ ↦ sublevel_sub le_rfl _ d⟩

public theorem dyadic_radial :
    Tendsto (fun m ↦ -2 * (volume.real (dyadic m) : ℂ)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  simp only [dyadic_eq]
  exact (radial le_rfl).comp dyadic_time

end Optimal

end
end MandelbrotArea.Periods.Renorm.Visits
