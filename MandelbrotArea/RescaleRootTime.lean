module

public import MandelbrotArea.RescaleFreeSamples
public import MandelbrotArea.RamifiedFloor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A uniform recurrence restriction from the shortest moving preimage
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

/-- One arbitrarily small factor suffices to make the running
maximum of the products little-o of 4^n on a fixed error interval. -/
public lemma product_late (s : InfiniteReturns c) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, upperProduct c ε j ≤ ε*4^n := by
  obtain ⟨k,v⟩ := (often s p).exists
  have d (l) (t : k+1 ≤ l) : upperProduct c ε l ≤ ε*4^l := by
    induction l, t using Nat.le_induction with
    | base =>
      have h : factorAt c ε k ≤ ε*4 :=
        (min_le_right _ _).trans (by linarith only [v])
      rw [product_step,pow_succ',← mul_assoc]
      exact mul_le_mul h (product_le p.le _ _) (product_nonneg p.le _ _) (by positivity)
    | succ l _ ih =>
      rw [product_step,pow_succ',mul_left_comm ε]
      exact mul_le_mul (min_le_left _ _) ih (product_nonneg p.le _ _) (by norm_num)
  have g := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).const_mul_atTop p
  filter_upwards [g.eventually_ge_atTop (4^k)] with n h
  intro j e
  by_cases t : k+1 ≤ j
  · exact (d j t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) e) p.le)
  exact (product_le p.le _ _).trans ((pow_le_pow_right₀ (by norm_num) (by omega : j ≤ k)).trans h)

public theorem root_time (s : InfiniteReturns c) (q : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ zeros c n, K^2 < (4^n)^2*dist z c := by
  let L : ℝ := 1+10^59*1
  have l : 0 < L := by unfold L; positivity
  let ε := 1/(4*K*L)
  have p : 0 < ε := by unfold ε; positivity
  have G : 4*K*L*ε = 1 := by unfold ε; field_simp
  have a := s.exceptional_mem
  have T := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)
  filter_upwards [product_late s p,T.eventually_ge_atTop (K^2)] with n h v
  intro y u
  obtain ⟨Z,w⟩ := nearest (proximity_pos a.2 n) (gap_clear c n)
  obtain ⟨j,o,e⟩ := w.member
  obtain ⟨x,F⟩ := Ramified.root c (Z c)
  have r : (quad c)^[j+1] x = 0 := by rw [iterate_succ_apply,F,e]
  have V : ‖x‖^2 = dist (Z c) c := by rw [← F,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have m := automatic le_rfl r o (fun z p ↦ by rw [V,one_mul];exact w.least _ p)
  have b : 1 ≤ L*‖mulAt c x (j+1)‖ :=
    m.center le_rfl (fun _ _ l ↦ a.2 (mem_iUnion.mpr ⟨_,l⟩)) r
  by_contra! J
  have P : 4^n*‖x‖ ≤ K := le_of_sq_le_sq (by
    rw [mul_pow,V]
    exact (mul_le_mul_of_nonneg_left (w.least _ u) (sq_nonneg _)).trans J) q.le
  have d : ‖x‖^2*4^n ≤ 1 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^n)
    linarith only [v,pow_le_pow_left₀ (by positivity) P 2]
  have E (i) (t : i < j) : ‖x‖^2 * upperProduct c ε i ≤ ε := by
    apply (mul_le_mul_of_nonneg_left (h i (t.le.trans o)) (sq_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_left d p.le]
  have M := (shadow_product a p.le r E).2.trans
    (mul_le_mul_of_nonneg_left (h _ o) (by positivity))
  linarith only [G,b,mul_le_mul_of_nonneg_left M l.le,
    mul_le_mul_of_nonneg_right P (show 0 ≤ L*ε by positivity)]

public theorem critical_time (s : InfiniteReturns c) (q : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K < 4^n*‖critical n c‖ := by
  have u := one_pos.trans_le scale_one
  filter_upwards [root_time s (mul_pos q u)] with n h
  obtain ⟨y,v,d⟩ := first_root s.exceptional_mem.2 n
  have J := h y v
  by_contra! r
  have t := pow_le_pow_left₀ (by positivity) r 2
  rw [mul_pow] at t J
  have a := le_self_pow₀ scale_one (by decide : 2 ≠ 0)
  linarith only [J,mul_le_mul_of_nonneg_left d (sq_nonneg ((4:ℝ)^n)),
    mul_le_mul_of_nonneg_left t u.le,mul_le_mul_of_nonneg_left a (sq_nonneg K)]

open Ramified.Landing.FullPull.Gap

public theorem logarithmic_samples :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 1 ≤ B ∧
      ∀ c : ℂ, InfiniteReturns c → ¬Ample c → ∀ K r : ℝ, 0 < K → 0 < r →
        ∃ᶠ n in atTop, ‖critical n c‖ < r ∧ ‖dyn c (n+1)‖ ≤ A ∧ Shielded c n B ∧
          ∀ m : ℕ, 4^m*‖critical n c‖ ≤ K →
            proximity c (n-1) < (1+δ)*proximity c (n+1+m) := by
  obtain ⟨A,a,U⟩ := product_samples
  refine ⟨A,a,?_⟩
  intro δ p
  obtain ⟨B,C,b,v,W⟩ := U _ p
  refine ⟨B,b,?_⟩
  intro c s f K r k q
  have T := one_pos.trans_le v
  apply ((W c s f K r k q).and_eventually (critical_time s k)).mono
  rintro n ⟨⟨d,y,x,J⟩,E⟩
  refine ⟨d,y,x,?_⟩
  intro m e
  have l : m ≤ n := by
    by_contra! h
    exact E.not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h.le)
      (norm_nonneg _)).trans e)
  apply J m l
  intro j w
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right ((product_le (by positivity) _ _).trans
    (pow_le_pow_right₀ (by norm_num) w)) (norm_nonneg _)).trans e

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
