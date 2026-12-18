module

public import MandelbrotArea.RescalePowerDepth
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
# Deep critical returns persist throughout fixed smaller parameter disks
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

namespace Powers
variable {C U₀ : ℝ}

/-- Compare the last preimage with the entire preceding family,
using two choices of a nearest root at the base point. -/
public lemma transported (s : c ∉ attracting) (w : 0 < R) (g : clear c R (n+1))
    (p : 1 ≤ A) (t : 1 ≤ H) (b : 1 ≤ B) (k : 1 ≤ K)
    (u : ‖dyn c (n+1)‖ ≤ A) (h : Contacts.Deep c n (1000*(A*B)))
    (q : 0 < D) (v : r+D ≤ R) (e : r ≤ H*D) (l : dist a c + D ≤ r)
    (y : thickness H * K^2 * ratioBound H A ≤ T) (z : 1 ≤ T)
    (L : Punctures.cost (2*H) T * scaleCost ≤ B) :
    Contacts.Deep a n K ∧ ‖dyn a (n+1)‖ ≤ freeCost H A := by
  obtain ⟨Y,F⟩ := nearest w g
  have u₀ : Contacts.Deep c n (1000*A) := weaker h
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans p) b) (by norm_num))
  have S := shield s p u u₀ _ F.member
  have Q := F.moved s q v t e l le_rfl p S
  refine ⟨?_,F.free_dynamic s q v t e l le_rfl p S⟩
  intro i d
  have P : clear c R (n-1+1) := fun _ x _ o ↦ g _ x _ (by omega)
  obtain ⟨Z,G⟩ := nearest w P
  have E : a ∈ ball c r := mem_ball.mpr (by linarith only [q,l])
  have I := G.uniform s q v t e E (show i ≤ n-1 by omega)
  by_contra! U
  have N : dist (Z a) a ≤ T * dist (Y a) a := by
    have X := thickness_pos t
    apply I.trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) U.le 2) X.le).trans
    rw [mul_pow,← mul_assoc]
    refine (mul_le_mul_of_nonneg_left Q (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right y dist_nonneg
  obtain ⟨j,m,W⟩ := G.root
  obtain ⟨j',m',W'⟩ := F.root
  have J : Core c R r D (2*H) := ⟨q,by linarith only [v],by linarith only [e]⟩
  have Z₀ := compare_roots g J (m.trans (Nat.sub_le _ _)) m' W W' (ball_subset_closedBall E)
    (mem_closedBall_self (dist_nonneg.trans (mem_ball.mp E).le)) z N
  obtain ⟨x,x₁,x₂⟩ := first_root s n
  have V := early (LocalSize.no_zero s n) p b u h j (by omega) (W.ends _ (mem_ball_self w))
  apply V.not_ge
  refine Z₀.trans ((mul_le_mul_of_nonneg_left ((F.least _ x₁).trans x₂)
    (zero_le_one.trans (cost_one z _))).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right L (sq_nonneg _)

public theorem transfer (p : 1 ≤ A) (t : 1 ≤ H) (k : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c a : ℂ} {n : ℕ} {R r D : ℝ}, c ∉ attracting →
      0 < R → clear c R (n+1) → ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n B →
      0 < D → r+D ≤ R → r ≤ H*D → dist a c + D ≤ r →
      Contacts.Deep a n K ∧ ‖dyn a (n+1)‖ ≤ freeCost H A := by
  let T := max 1 (thickness H*K^2*ratioBound H A)
  have z : 1 ≤ T := le_max_left _ _
  let B := Punctures.cost (2*H) T * scaleCost
  have b : 1 ≤ B := one_le_mul_of_one_le_of_one_le (cost_one z _) scale_one
  exact ⟨1000*(A*B),by linarith only [one_le_mul_of_one_le_of_one_le p b],
    fun s w g u h q v e l ↦ transported s w g p t b k u h q v e l (le_max_right _ _) z le_rfl⟩

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
