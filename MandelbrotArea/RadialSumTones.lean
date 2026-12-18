module

public import MandelbrotArea.RadialSumDiscount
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
# The Fourier weights of the squared-root statistics
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

open Polynomial

@[expose] public def grain (p : ℕ) (w : ℂ) := if w^p = 1 then area p / p else 0

@[expose] public def intensity (w : ℂ) := ∑' p, grain p w

public lemma grain_nonneg (p : ℕ) (w : ℂ) : 0 ≤ grain p w := by
  rw [grain]
  split
  · exact div_nonneg (area_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

public lemma grain_small (p : ℕ) (w : ℂ) : grain p w ≤ area p := by
  rcases p.eq_zero_or_pos with rfl|h
  · simp [grain,area,layer_zero]
  rw [grain]
  split
  · exact div_le_self (area_nonneg _) (by exact_mod_cast h)
  · exact area_nonneg _

public lemma grain_sum (w : ℂ) : Summable (fun p ↦ grain p w) :=
  area_sum.of_nonneg_of_le (fun _ ↦ grain_nonneg _ _) (fun _ ↦ grain_small _ _)

public theorem intensity_pos (a : 0 < p) (h : w^p = 1) : 0 < intensity w := by
  apply lt_of_lt_of_le _ ((grain_sum w).le_tsum p (fun i _ ↦ grain_nonneg i w))
  rw [grain,ite_eq_left h]
  exact div_pos (layer_pos a) (by positivity)

public lemma grain_support (p : ℕ) (w : ℂ) (e : w ∉ nthRootsFinset p (1:ℂ)) :
    grain p w = 0 := by
  rcases p.eq_zero_or_pos with rfl|h
  · simp [grain]
  exact ite_eq_right (fun v ↦ e ((mem_nthRootsFinset h _).mpr v))

public lemma grain_circle (p : ℕ) (w : ℂ) (v : ‖w‖ ≠ 1) : grain p w = 0 := by
  rcases p.eq_zero_or_pos with rfl|h
  · simp [grain]
  exact ite_eq_right (fun e ↦ v (root_norm h w e))

public lemma grain_total (p : ℕ) : ∑' w, grain p w = area p := by
  rcases p.eq_zero_or_pos with rfl|h
  · simp [grain,area,layer_zero]
  rw [tsum_eq_sum (grain_support p)]
  have e : ∀ w ∈ nthRootsFinset p (1:ℂ), grain p w = area p / p :=
    fun w d ↦ ite_eq_left ((mem_nthRootsFinset h _).mp d)
  have t := (primitive h).card_nthRootsFinset
  rw [Finset.sum_congr rfl e,Finset.sum_const,t,nsmul_eq_mul]
  field_simp

public lemma all_grains : Summable (Function.uncurry grain) := by
  apply (summable_prod_of_nonneg (fun z ↦ grain_nonneg z.1 z.2)).mpr
  refine ⟨fun p ↦ summable_of_ne_finset_zero (s:=nthRootsFinset p (1:ℂ))
    (grain_support p),?_⟩
  simp only [grain_total]
  exact area_sum

public lemma intensity_summable : Summable intensity := all_grains.prod_symm.prod

public theorem intensity_total : (∑' w, intensity w) = volume.real attracting := by
  unfold intensity
  rw [all_grains.tsum_comm]
  simp only [grain_total,area,attracting,Grid.sum_area]

public lemma grain_doubled (p : ℕ) (w : ℂ) :
    grain p (w^2) - grain p w = Periods.share p w := by
  rw [grain,grain,Periods.share,pow_right_comm]
  simp only [sq_eq_one_iff]
  by_cases e : w^p = 1
  · norm_num [e]
  · simp [e]

public theorem radial (v : ‖w‖ = 1) :
    scaledRadial w = -2 * (↑(intensity (w^2) - intensity w):ℂ) := by
  rw [scaledRadial_eq v,atom,intensity,intensity,← (grain_sum _).tsum_sub (grain_sum _)]
  simp only [grain_doubled]

@[expose] public def wave (n p : ℕ) (w : ℂ) := (grain p w:ℂ) * w^n

public lemma wave_sum (n : ℕ) : Summable (Function.uncurry (wave n)) := by
  apply Summable.of_norm_bounded all_grains
  rintro ⟨p,w⟩
  simp only [Function.uncurry,wave,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (grain_nonneg p w),norm_pow]
  by_cases v : ‖w‖ = 1
  · rw [v,one_pow,mul_one]
  · rw [grain_circle _ _ v,zero_mul]

public lemma wave_tone (n p : ℕ) : (∑' w, wave n p w) = (selected n p:ℂ) := by
  rcases p.eq_zero_or_pos with rfl|h
  · simp [wave,grain,selected,area,layer_zero]
  by_cases v : p ∣ n
  · rw [selected,ite_eq_left v,← grain_total p,Complex.ofReal_tsum]
    refine tsum_congr fun w ↦ ?_
    by_cases e : w^p = 1
    · obtain ⟨k,rfl⟩ := v
      rw [wave,pow_mul,e,one_pow,mul_one]
    · simp [wave,grain,e]
  have t : rotor p ^ n ≠ 1 := mt ((primitive h).pow_eq_one_iff_dvd n).mp v
  have y : rotor p ^ n * (∑' w, wave n p w) = ∑' w, wave n p w := by
    rw [← tsum_mul_left]
    refine Eq.trans ?_ ((Equiv.mulLeft₀ (rotor p) ((primitive h).ne_zero h.ne')).tsum_eq
      (wave n p))
    apply tsum_congr
    intro w
    change rotor p ^ n * wave n p w = wave n p (rotor p * w)
    simp only [wave,grain,mul_pow,(primitive h).pow_eq_one,one_mul]
    ring
  rw [selected,ite_eq_right v,Complex.ofReal_zero]
  exact (mul_eq_zero.mp (show (rotor p ^ n - 1) * (∑' w, wave n p w) = 0 by
    rw [sub_mul,one_mul,y,sub_self])).resolve_left (sub_ne_zero.mpr t)

public theorem expansion (n : ℕ) :
    (∑' w, (intensity w:ℂ) * w^n) = (result n:ℂ) := by
  have t := (wave_sum n).tsum_comm.symm
  simp_rw [wave_tone] at t
  rw [← Complex.ofReal_tsum,selected_total] at t
  rw [t]
  simp only [intensity,Complex.ofReal_tsum,← tsum_mul_right,wave]

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
