module

public import MandelbrotArea.RadialSumTones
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

/-!
# Frequency extraction from convergent sums of unit characters
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

@[expose] public def listen (F : ℕ → ℂ) (w : ℂ) (n : ℕ) :=
  (∑ i ∈ Finset.range n, F i * (conj w)^i) / (n:ℂ)

public lemma listen_zero {F : ℕ → ℂ} (t : Tendsto F atTop (𝓝 0)) (h : ‖w‖ = 1) :
    Tendsto (listen F w) atTop (𝓝 0) := by
  have u : IsBoundedUnder (· ≤ ·) atTop (norm ∘ (fun i : ℕ ↦ (conj w)^i)) := by
    refine ⟨1,?_⟩
    rw [eventually_map]
    refine Eventually.of_forall fun i ↦ ?_
    simp only [Function.comp_apply,norm_pow,Complex.norm_conj,h,one_pow,le_refl]
  have y := (t.zero_mul_isBoundedUnder_le u).cesaro_smul
  exact y.congr fun i ↦ by
    rw [listen,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

@[expose] public def kernel (z : ℂ) (n : ℕ) :=
  (∑ i ∈ Finset.range n, z^i) / (n:ℂ)

public lemma kernel_le (u : ‖z‖ = 1) (n : ℕ) : ‖kernel z n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl|h
  · simp [kernel]
  rw [kernel,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact (norm_sum_le _ _).trans_eq (by simp [u])

public lemma kernel_limit (u : ‖z‖ = 1) (d : z ≠ 1) :
    Tendsto (kernel z) atTop (𝓝 0) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ ↦ norm_nonneg _) ?_ (show Tendsto (fun n : ℕ ↦ (2 / ‖z-1‖) / (n:ℝ)) atTop
      (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  intro n
  rw [sub_zero,kernel,geom_sum_eq d,norm_div,Complex.norm_natCast,norm_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
    (Nat.cast_nonneg _)
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,u,one_pow,norm_one]; norm_num)

public lemma coincidence (a : ‖w‖ = 1) : z * conj w = 1 ↔ z = w := by
  have b : w * conj w = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,a]; norm_num
  exact ⟨fun h ↦ mul_right_cancel₀ (right_ne_zero_of_mul (b.trans_ne one_ne_zero))
    (h.trans b.symm),fun e ↦ e.symm ▸ b⟩

public structure Signal (f : ℂ → ℂ) : Prop where
  summable : Summable (fun w ↦ ‖f w‖)
  off : ∀ w, ‖w‖ ≠ 1 → f w = 0

@[expose] public def signal (f : ℂ → ℂ) (n : ℕ) := ∑' w, f w * w^n

public lemma Signal.powers (h : Signal f) (n : ℕ) :
    Summable (fun w ↦ f w * w^n) := by
  apply Summable.of_norm_bounded h.summable
  intro w
  by_cases v : ‖w‖ = 1
  · simp [v]
  · simp [h.off w v]

public lemma Signal.listen_eq (h : Signal f) (w : ℂ) (n : ℕ) :
    listen (signal f) w n = ∑' z, f z * kernel (z * conj w) n := by
  have j (i : ℕ) (_ : i ∈ Finset.range n) :=
    (h.powers i).mul_right ((conj w)^i)
  simp only [listen,signal,← tsum_mul_right]
  rw [← Summable.tsum_finsetSum j,← tsum_div_const]
  refine tsum_congr fun z ↦ ?_
  simp only [kernel,← mul_div_assoc,Finset.mul_sum,mul_pow,mul_assoc]

public theorem Signal.extract (h : Signal f) (a : ‖w‖ = 1) :
    Tendsto (listen (signal f) w) atTop (𝓝 (f w)) := by
  have u (z : ℂ) (v : ‖z‖ = 1) : ‖z * conj w‖ = 1 := by
    rw [norm_mul,Complex.norm_conj,a,v,one_mul]
  have t : Tendsto (fun n ↦ ∑' z, f z * kernel (z * conj w) n)
      atTop (𝓝 (∑' z, if z = w then f w else 0)) := by
    refine tendsto_tsum_of_dominated_convergence h.summable (fun z ↦ ?_)
      (Eventually.of_forall fun n z ↦ ?_)
    · by_cases e : z = w
      · subst z
        rw [ite_eq_left (rfl : w = w),(coincidence a).mpr rfl]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop 0] with n b
        simp [kernel,show (n:ℂ) ≠ 0 by exact_mod_cast b.ne']
      · rw [ite_eq_right e]
        by_cases v : ‖z‖ = 1
        · have d := (kernel_limit (u z v) (mt (coincidence a).mp e)).const_mul (f z)
          rwa [mul_zero] at d
        · simp [h.off z v]
    · by_cases v : ‖z‖ = 1
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (kernel_le (u z v) n)
      · simp [h.off z v]
  rw [tsum_ite_eq] at t
  exact t.congr fun n ↦ (h.listen_eq _ n).symm

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
