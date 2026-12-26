module

public import MandelbrotArea.WindowTransferBasic
import MandelbrotArea.WindowTransferFactor
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Ray.Analytic.Analytic
import Ray.Schwarz.Mobius

/-!
# Locating a root of a window polynomial from a small value
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

private lemma test_level_nonneg (N : ℕ) : 0 ≤ level N := by
  unfold level
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) N]

private lemma test_level_power {k N : ℕ} (n : k ≤ N) : 1/2 ≤ level N ^ k := by
  refine le_trans ?_ (one_add_mul_sub_le_pow (show -1 ≤ level N by
    linarith [test_level_nonneg N]) k)
  have h : (k : ℝ) ≤ N := by exact_mod_cast n
  unfold level
  field_simp
  linarith

/-- Remove the linear factors from a finite Blaschke product by divided
differences. This also works if the chart is constant at a root. -/
private lemma test_product {K : Set ℂ} {f : ℂ → ℂ} (a : AnalyticOnNhd ℂ f K)
    (m : MapsTo f K disk) (N : ℕ) (S : Multiset ℂ) (s : ∀ w ∈ S, w ∈ K) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G K ∧ ∀ z ∈ K,
      ‖(S.map (fun w ↦ z-w)).prod‖ * ‖G z‖ ≤ 1 ∧
      ((∀ w ∈ S, level N ≤ sep (f z) (f w)) →
        level N ^ S.card ≤ ‖(S.map (fun w ↦ z-w)).prod‖ * ‖G z‖) := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 1,fun _ _ ↦ analyticAt_const,?_⟩
    simp
  | cons w S ih =>
    obtain ⟨G,u,v⟩ := ih (fun y hy ↦ s y (Multiset.mem_cons_of_mem hy))
    have hw := mem_ball_zero_iff.mp (m (s w (Multiset.mem_cons_self _ _)))
    let H := fun z ↦ dslope f w z / (1-conj (f w)*f z)
    have h : AnalyticOnNhd ℂ H K := fun z hz ↦
      (a z hz).dslope.fun_div (analyticAt_const.fun_sub (analyticAt_const.fun_mul (a z hz)))
        (mobius_denom_ne_zero hw (mem_ball_zero_iff.mp (m hz)))
    refine ⟨fun z ↦ H z * G z,fun z hz ↦ (h z hz).fun_mul (u z hz),?_⟩
    intro z hz
    have e : ‖z-w‖ * ‖H z‖ = sep (f z) (f w) := by
      unfold H sep
      rw [← norm_mul,← mul_div_assoc,← smul_eq_mul,sub_smul_dslope]
    have l : sep (f z) (f w) ≤ 1 := by
      have k := norm_mobius_lt_one hw (mem_ball_zero_iff.mp (m hz))
      rw [mobius_def,norm_div,norm_sub_rev] at k
      rw [sep,norm_div]
      exact k.le
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_mul,
      mul_mul_mul_comm,e,Multiset.card_cons,pow_succ']
    refine ⟨?_,fun t ↦ mul_le_mul (t w (Multiset.mem_cons_self _ _))
      ((v z hz).2 (fun y hy ↦ t y (Multiset.mem_cons_of_mem hy)))
      (pow_nonneg (test_level_nonneg N) _) (norm_nonneg _)⟩
    exact (mul_le_mul l (v z hz).1 (by positivity) zero_le_one).trans_eq (one_mul _)

/-- A polynomial small compared with its boundary values has an interior
root near the test point in any holomorphic disk coordinate. The roots
are counted with multiplicity, without a connectivity hypothesis. -/
public theorem small_factor {D : Set ℂ} {P : ℂ[X]} {x : ℂ} {δ : ℝ} {N : ℕ} {f : ℂ → ℂ}
    (o : IsOpen D) (b : Bornology.IsBounded D) (p : P ≠ 0)
    (d : 0 < δ) (t : ∀ z ∈ frontier D, δ ≤ ‖P.eval z‖)
    (a : AnalyticOnNhd ℂ f (closure D)) (m : MapsTo f (closure D) disk)
    (n : (inside D P).card ≤ N) (i : x ∈ D) (s : ‖P.eval x‖ < δ/2) :
    ∃ w ∈ inside D P, sep (f x) (f w) < level N := by
  obtain ⟨Q,q,k⟩ := inside_factor (D := D) p
  obtain ⟨G,u,v⟩ := test_product a m N (inside D P)
    (fun _ h ↦ subset_closure ((inside_mem p).mp h).1)
  have ne (z : ℂ) (hz : z ∈ closure D) : Q.eval z ≠ 0 := by
    by_cases j : z ∈ D
    · exact q z j
    have e : z ∈ frontier D := by rw [o.frontier_eq]; exact ⟨hz,j⟩
    have r := (norm_pos_iff.mp (d.trans_le (t z e)))
    rw [k z] at r
    exact left_ne_zero_of_mul r
  let R := fun z ↦ G z / Q.eval z
  have ar : AnalyticOnNhd ℂ R (closure D) := fun z hz ↦
    (u z hz).fun_div (AnalyticOnNhd.eval_polynomial Q z (mem_univ _)) (ne z hz)
  have e (z : ℂ) (hz : z ∈ closure D) :
      ‖P.eval z‖ * ‖R z‖ = ‖((inside D P).map (fun w ↦ z-w)).prod‖ * ‖G z‖ := by
    have nz := norm_ne_zero_iff.mpr (ne z hz)
    unfold R
    rw [k z,norm_mul,norm_div]
    field_simp
  have h : ‖R x‖ ≤ 1/δ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le b
      ar.differentiableOn.diffContOnCl ?_ (subset_closure i)
    intro z hz
    have j := frontier_subset_closure hz
    rw [le_div_iff₀ d,mul_comm]
    exact (mul_le_mul_of_nonneg_right (t z hz) (norm_nonneg _)).trans
      ((e z j).le.trans (v z j).1)
  by_contra! r
  have l := (test_level_power n).trans ((v x (subset_closure i)).2 r)
  rw [← e x (subset_closure i)] at l
  have j := l.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ d] at j
  linarith

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
