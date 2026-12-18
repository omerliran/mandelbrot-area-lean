module

public import MandelbrotArea.RadialSumExtract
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
# Asymptotic linear independence of the shifted polynomial statistics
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

variable {S : Finset ℕ} {b : ℕ → ℂ}

public lemma test_wave (a : ‖w‖ = 1) (u : 0 < intensity w)
    (t : Tendsto (fun n ↦ ∑ j ∈ S, b j * (difference (n+j):ℂ)) atTop (𝓝 0)) :
    ∑ j ∈ S, b j * w^j = 0 := by
  have r : Tendsto (fun n ↦ ∑ j ∈ S,
      b j * listen (fun i ↦ (difference (i+j):ℂ)) w n)
      atTop (𝓝 (∑ j ∈ S, b j * (factor * (intensity w:ℂ) * w^j))) :=
    tendsto_finsetSum _ fun j _ ↦ (coefficient a j).const_mul _
  have y := listen_zero t a
  have e (n : ℕ) : listen (fun n ↦ ∑ j ∈ S, b j * (difference (n+j):ℂ)) w n =
      ∑ j ∈ S, b j * listen (fun i ↦ (difference (i+j):ℂ)) w n := by
    simp only [listen,Finset.sum_mul,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div,
       mul_assoc]
    rw [Finset.sum_comm]
  have d := tendsto_nhds_unique r (y.congr e)
  have v : factor * (intensity w:ℂ) ≠ 0 :=
    mul_ne_zero factor_ne (Complex.ofReal_ne_zero.mpr u.ne')
  apply mul_left_cancel₀ v
  rw [mul_zero,← d,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

public lemma polynomial_identity (b : ℕ → ℂ) (S : Finset ℕ)
    (h : ∀ q, 0 < q → ∑ j ∈ S, b j * rotor q ^ j = 0) :
    ∀ j ∈ S, b j = 0 := by
  let P := ∑ j ∈ S, C (b j) * (X:ℂ[X])^j
  have v : P = 0 := by
    by_contra y
    have i : Injective (fun n : ℕ ↦ rotor (n+1)) := by
      intro n m e
      have t := IsPrimitiveRoot.iff_orderOf.mp (primitive (Nat.succ_pos n))
      rw [show rotor (n+1) = rotor (m+1) from e,
        IsPrimitiveRoot.iff_orderOf.mp (primitive (Nat.succ_pos m))] at t
      exact Nat.succ.inj t.symm
    apply infinite_range_of_injective i
    apply (finite_setOfPred_isRoot y).subset
    rintro _ ⟨n,rfl⟩
    change P.eval (rotor (n+1)) = 0
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact h _ (Nat.succ_pos _)
  intro j e
  have t : P.coeff j = 0 := by rw [v,coeff_zero]
  simp only [P,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,e,ite_true] at t
  exact t

public theorem independent
    (t : Tendsto (fun n ↦ ∑ j ∈ S, b j * (difference (n+j):ℂ)) atTop (𝓝 0)) :
    ∀ j ∈ S, b j = 0 :=
  polynomial_identity b S fun _ h ↦ test_wave ((primitive h).norm'_eq_one h.ne')
    (intensity_pos h (primitive h).pow_eq_one) t

public lemma bounded (j : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (norm ∘ (fun n : ℕ ↦ (difference (n+j):ℂ))) := by
  have y := (approximation.comp (show Tendsto (fun n : ℕ ↦ n+j) atTop atTop from
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n j) tendsto_id)).norm
  rw [norm_zero] at y
  refine ⟨1 + ‖factor‖ * volume.real attracting,?_⟩
  rw [eventually_map]
  filter_upwards [y.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n e h
  have u : result (n+j) ≤ volume.real attracting := by
    rw [result,ite_eq_right (by omega)]
    exact measureReal_mono (subset_iUnion test _) (measure_ne_top_of_subset all_subset Interior.finite_M)
  have a : 0 ≤ result (n+j) := by rw [result]; split <;> exact measureReal_nonneg
  have t : ‖factor * (result (n+j):ℂ)‖ ≤ ‖factor‖ * volume.real attracting := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a]
    exact mul_le_mul_of_nonneg_left u (norm_nonneg _)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (le_of_lt e) t)

public theorem varying {F : ℕ → ℕ → ℂ}
    (t : Tendsto (fun n ↦ ∑ j ∈ S, F n j * (difference (n+j):ℂ)) atTop (𝓝 0))
    (l : ∀ j ∈ S, Tendsto (fun n ↦ F n j) atTop (𝓝 (b j))) :
    ∀ j ∈ S, b j = 0 := by
  have u : Tendsto (fun n ↦ ∑ j ∈ S, (F n j - b j) * (difference (n+j):ℂ))
      atTop (𝓝 (∑ _j ∈ S, (0:ℂ))) := by
    refine tendsto_finsetSum S (fun j e ↦ ?_)
    have y := (l j e).sub_const (b j)
    rw [sub_self] at y
    exact y.zero_mul_isBoundedUnder_le (bounded j)
  rw [Finset.sum_const_zero] at u
  have v := t.sub u
  rw [sub_zero] at v
  apply independent
  refine v.congr fun n ↦ ?_
  simp only [sub_mul,Finset.sum_sub_distrib,sub_sub_cancel]

public lemma normalize (P : ℂ[X]) (h : P.natDegree ≤ d) :
    Tendsto (fun n : ℕ ↦ P.eval (n:ℂ) / (n:ℂ)^d) atTop (𝓝 (P.coeff d)) := by
  have v : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (d+1),
      P.coeff j * ((n:ℂ)⁻¹)^(d-j)) atTop
      (𝓝 (∑ j ∈ Finset.range (d+1), P.coeff j * (0:ℂ)^(d-j))) :=
    tendsto_finsetSum _ fun j _ ↦
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).pow (d-j)).const_mul _
  have y : (∑ j ∈ Finset.range (d+1), P.coeff j * (0:ℂ)^(d-j)) = P.coeff d := by
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self d))]
    · rw [Nat.sub_self,pow_zero,mul_one]
    · intro j e n
      have g := Finset.mem_range.mp e
      rw [zero_pow (by omega),mul_zero]
  rw [y] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with n e
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h),Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j b
  rw [inv_pow_sub₀ (by exact_mod_cast e.ne' : (n:ℂ) ≠ 0)
    (Nat.le_of_lt_succ (Finset.mem_range.mp b))]
  ring

/-- Even an asymptotic recurrence with polynomial coefficients must be trivial. -/
public theorem no_polynomial {P : ℕ → ℂ[X]}
    (t : Tendsto (fun n : ℕ ↦ ∑ j ∈ S, (P j).eval (n:ℂ) * (difference (n+j):ℂ))
      atTop (𝓝 0)) : ∀ j ∈ S, P j = 0 := by
  intro j e
  by_contra y
  classical
  let R := S.filter (fun i ↦ P i ≠ 0)
  have v : R.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨e,y⟩⟩
  obtain ⟨i,b,h⟩ := R.exists_max_image (fun i ↦ (P i).natDegree) v
  let d := (P i).natDegree
  have u (l : ℕ) (a : l ∈ S) : (P l).natDegree ≤ d := by
    by_cases g : P l = 0
    · simp [g]
    · exact h l (Finset.mem_filter.mpr ⟨a,g⟩)
  have k := t.mul ((tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).pow d)
  rw [zero_mul] at k
  have z : Tendsto (fun n : ℕ ↦ ∑ l ∈ S,
      ((P l).eval (n:ℂ) / (n:ℂ)^d) * (difference (n+l):ℂ)) atTop (𝓝 0) := by
    refine k.congr fun m ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have s := varying (b:=fun l ↦ (P l).coeff d) z (fun l a ↦ normalize (P l) (u l a))
  obtain ⟨a,g⟩ := Finset.mem_filter.mp b
  exact (leadingCoeff_ne_zero.mpr g) (s i a)

public theorem no_recurrence {P : ℕ → ℂ[X]}
    (t : ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ S, (P j).eval (n:ℂ) * (difference (n+j):ℂ) = 0) :
    ∀ j ∈ S, P j = 0 :=
  no_polynomial (tendsto_const_nhds.congr' (t.mono fun _ e ↦ e.symm))

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
