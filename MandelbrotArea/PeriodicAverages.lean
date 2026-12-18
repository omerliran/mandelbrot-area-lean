module

public import MandelbrotArea.PeriodicRemainder
public import MandelbrotArea.TraceTail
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A concentration lemma for sequences supported near multiples
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

variable {F G : ℕ → ℝ} {δ₀ : ℝ}

public lemma harmonic_small (s : Summable (fun n : ℕ ↦ F n / n)) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ * ∑ j ∈ Finset.range n, F (j+1)) atTop (𝓝 0) := by
  let a j := F (j+1) / (j+1:ℝ)
  let S n := ∑ j ∈ Finset.range n, a j
  have u : Summable a := by
    simpa [a] using (summable_nat_add_iff 1).mpr s
  have v : Tendsto S atTop (𝓝 (∑' j, a j)) := u.hasSum.tendsto_sum_nat
  have k := v.sub v.cesaro
  rw [sub_self] at k
  have e (n : ℕ) :
      (∑ j ∈ Finset.range n, F (j+1)) = n * S n - ∑ j ∈ Finset.range n, S j := by
    induction n with
    | zero => simp
    | succ n ih =>
      have b : S (n+1) = S n + a n := Finset.sum_range_succ _ _
      rw [Finset.sum_range_succ,Finset.sum_range_succ S,ih,b,Nat.cast_succ]
      have t : (n+1:ℝ) * a n = F (n+1) := by unfold a; field_simp
      linarith
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0] with n p
  have y : 0 < (n:ℝ) := by exact_mod_cast p
  rw [e,mul_sub,← mul_assoc,inv_mul_cancel₀ y.ne',one_mul]

public lemma multiple_count (q n : ℕ) :
    q * ((Finset.range n).filter (fun i ↦ q ∣ i+1)).card ≤ n := by
  rw [← show n/q = ((Finset.range n).filter (fun i ↦ q ∣ i+1)).card from ?_]
  · exact Nat.mul_div_le _ _
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  symm
  apply Finset.card_bij (fun i _ ↦ i+1)
  · intro i m
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc] at *
    exact ⟨⟨by omega,by omega⟩,m.2⟩
  · exact fun _ _ _ _ h ↦ Nat.succ.inj h
  · intro i m
    simp only [Finset.mem_filter,Finset.mem_Ioc] at m
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero m.1.1.ne'
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr m.1.2,m.2⟩,rfl⟩

public lemma multiple_total (F : ℕ → ℝ) (q n : ℕ) :
    (∑ i ∈ Finset.range n, F (i+1)) =
      (∑ i ∈ (Finset.range n).filter (fun i ↦ q ∣ i+1), F (i+1)) +
        ∑ i ∈ Finset.range n, if q ∣ i+1 then 0 else F (i+1) := by
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

public theorem multiple_spikes (p : 0 < q) (d : 0 < t)
    (s : Summable (fun n : ℕ ↦ if q ∣ n then 0 else F n / n))
    (h : ∃ᶠ n : ℕ in atTop, t*n < ∑ j ∈ Finset.range n, F (j+1)) :
    ∃ᶠ n : ℕ in atTop, q*(t/2)^2 * n <
      ∑ j ∈ (Finset.range n).filter (fun i ↦ q ∣ i+1), F (j+1)^2 := by
  let G i := if q ∣ i then 0 else F i
  have e : Summable (fun n : ℕ ↦ G n / n) := by simpa [G,ite_div] using s
  have k := (harmonic_small e).eventually_lt_const (half_pos d)
  apply (h.and_eventually (k.and (eventually_gt_atTop 0))).mono
  intro n u
  obtain ⟨a,b,v⟩ := u
  have l : 0 < (n:ℝ) := by exact_mod_cast v
  rw [multiple_total F q] at a
  rw [inv_mul_lt_iff₀ l] at b
  let I := (Finset.range n).filter (fun i ↦ q ∣ i+1)
  have g : t/2*n < ∑ j ∈ I, F (j+1) := by unfold G at b; unfold I; linarith only [a,b]
  have y := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1:ℝ)) (fun j ↦ F (j+1))
  simp only [one_mul,one_pow, Finset.sum_const,nsmul_eq_mul,mul_one] at y
  have o : (q:ℝ) * I.card ≤ n := by exact_mod_cast multiple_count q n
  have f := (pow_lt_pow_left₀ g (by positivity) (show 2 ≠ 0 by decide)).trans_le y
  apply lt_of_mul_lt_mul_left _ l.le
  change _ < (n:ℝ) * ∑ j ∈ I, F (j+1)^2
  linarith only [mul_lt_mul_of_pos_left f (show 0 < (q:ℝ) by exact_mod_cast p),
    mul_le_mul_of_nonneg_right o (show 0 ≤ ∑ j ∈ I, F (j+1)^2 from
      Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]

end
end MandelbrotArea.Periods.Susceptibility
