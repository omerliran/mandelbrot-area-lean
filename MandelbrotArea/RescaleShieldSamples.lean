module

public import MandelbrotArea.RescaleLongGap
public import MandelbrotArea.RimReturnGapLocalCoverage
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
# Shielded returns that are local derivative records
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

open Ramified.Landing.FullPull.Gap MandelbrotArea.Univalent

public theorem shielded_samples :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ K : ℝ, 0 ≤ K → ∃ B : ℝ, 1 ≤ B ∧
      ∀ c : ℂ, InfiniteReturns c →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ‖critical k c‖ < ε ∧
        ‖dyn c (k+1)‖ ≤ A ∧ Local.Scaled c (k+1) A K ∧ Shielded c k B := by
  obtain ⟨_,η,_,_,_,h⟩ := guided_samples
  let A := max 2 (4*stretch (1-η)^2)
  have p : 2 ≤ A := le_max_left _ _
  refine ⟨A,p,?_⟩
  intro K o
  have p' : 1 ≤ A := by linarith only [p]
  have h' : 1 ≤ Real.exp (2*K*A) := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨Real.exp (2*K*A)*A,one_le_mul_of_one_le_of_one_le h' p',?_⟩
  intro c s ε e
  rw [frequently_atTop]
  intro N
  obtain ⟨j,_,r⟩ := (Finset.range (N+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  let R := min ε ‖critical j c‖
  have t : 0 < R := lt_min e (norm_pos_iff.mpr (s.no_center j))
  let δ := Real.sqrt (R^2/Real.exp (2*K*A))
  have y : 0 < δ := by unfold δ;positivity
  obtain ⟨k,v,_,_,_,Y⟩ := (h c s δ y).exists
  have d : Real.exp (2*K*A) * dist (critical (k+1) c) c < R^2 := by
    rw [square_distance]
    have W := pow_lt_pow_left₀ v (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
    unfold δ at W
    rw [Real.sq_sqrt (by positivity)] at W
    exact (lt_div_iff₀' (Real.exp_pos _)).mp W
  have u : ‖dyn c (k+1)‖ ≤ A := Y.upper.trans (le_max_right _ _)
  obtain ⟨i,⟨l,g⟩,b,F,V⟩ := Local.select p o (Nat.succ_pos _) u
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have U := ((le_mul_of_one_le_left dist_nonneg
    (Real.one_le_exp_iff.mpr (by positivity))).trans V).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left u (by positivity))) dist_nonneg)
  obtain ⟨Z,T⟩ := lt_min_iff.mp (lt_of_pow_lt_pow_left₀ 2 t.le
    (show ‖critical i c‖^2 < R^2 by rw [← square_distance];exact U.trans_lt d))
  refine ⟨i,le_of_not_gt (fun q ↦ T.not_ge (r i (Finset.mem_range.mpr (by omega)))),
    Z,b.trans u,F,?_⟩
  intro j h x w
  rw [square_distance,square_distance] at U
  rw [mul_assoc]
  apply U.trans
  exact mul_le_mul_of_nonneg_left ((Y.shielded j (by omega) x w).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)) (Real.exp_pos _).le

public lemma first_root (s : c ∉ attracting) (n : ℕ) :
    ∃ y ∈ zeros c n, dist y c ≤ scaleCost*‖critical n c‖^2 := by
  obtain ⟨Y,z⟩ := nearest (proximity_pos s n) (gap_clear c n)
  have h := z.bound s (mem_ball_self (half_pos z.pos)) le_rfl
  refine ⟨_,z.member,h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans (cost_one le_rfl _))

public theorem length (v : 0 < δ) (w : 1 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℂ} {n m : ℕ}, c ∈ exceptional → Shielded c n B →
      6^m * ‖critical n c‖ ≤ ε →
      proximity c n < (1+δ)*proximity c (n+1+m) := by
  obtain ⟨C,t,h⟩ := logarithmic v w
  have l := one_pos.trans_le scale_one
  have p := one_pos.trans_le t
  let ε := Real.sqrt (1/(256*C*scaleCost))
  have q : 0 < ε := by unfold ε;positivity
  refine ⟨ε,q,?_⟩
  intro c n m s u a
  obtain ⟨y,b,j⟩ := first_root s.2 n
  refine h s u ⟨y,b,?_⟩
  have P := pow_le_pow_left₀ (by positivity) a 2
  unfold ε at P
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at P
  linarith only [P,mul_le_mul_of_nonneg_left j (show 0 ≤ C * ((6:ℝ)^m)^2 by positivity)]

public lemma small_step (p : 0 < δ) : ∃ γ : ℝ, 0 < γ ∧ (1+γ)^2 ≤ 1+δ := by
  refine ⟨min 1 (δ/3),lt_min one_pos (by positivity),?_⟩
  have h := min_le_left 1 (δ/3)
  have v := min_le_right 1 (δ/3)
  have t : 0 ≤ min 1 (δ/3) := le_min zero_le_one (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h t,v]

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
