module

public import MandelbrotArea.RimReturnEarlier
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Vanishing slopes at any bounded landing before a first entrance
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

/-- The normalized derivative of a sheet landing at bounded quadratic
distance from c vanishes if its inverse orbit has no earlier entrance. -/
public lemma Missing.slopes (a : Missing c) (y : 1 ≤ T) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L d i g}, 0 < L → L < δ → 0 < d → d ≤ L →
      Chart c d i (linear d) g → (∀ j < i, L ≤ ‖(quad c)^[j] (g 0)‖) →
      dist (g 0) c ≤ (T*L)^2 → ‖deriv g 0‖ ≤ ε*L^2 := by
  have t := zero_lt_one.trans_le y
  have e : ¬Repeats c (2*T/ε) T := fun z ↦ a ⟨_,_,by positivity,y,z⟩
  unfold Repeats at e
  push Not at e
  obtain ⟨δ,m,h⟩ := e
  refine ⟨δ/T,by positivity,?_⟩
  intro L d i g u v b k w l z
  obtain ⟨x,j⟩ := Ramified.root c (g 0)
  have q : ‖x‖ ≤ T * L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [(square_phase i j).1,← dist_eq_norm,dist_comm]
    exact z
  have H : 2*T/ε < ‖mulAt c x (i+1)‖ := by
    refine lt_of_not_ge fun o ↦ h _ (Nat.succ_pos i) x
      (q.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ t).mp v)) ⟨?_,?_,o⟩
    · rw [iterate_succ_apply,j,w.solves 0 origin,w.base]
    rintro (_|b₀) r
    · rw [iterate_zero_apply]
      exact le_mul_of_one_le_left (norm_nonneg _) y
    rw [iterate_succ_apply,j]
    exact q.trans (mul_le_mul_of_nonneg_left (l b₀ (by omega)) t.le)
  have d₀ : deriv (linear d) 0 = (d:ℂ) := by
    change deriv (fun y : ℂ ↦ (d:ℂ)*y) 0 = (d:ℂ)
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (d:ℂ)).deriv
  have Q : ‖mulAt c x (i+1)‖ * ‖deriv g 0‖ = 2 * ‖x‖ * d := by
    rw [View.root_weight j,mul_assoc,w.slope origin,d₀,
      Complex.norm_real,Real.norm_of_nonneg b.le]
  have M := mul_le_mul_of_nonneg_right ((div_lt_iff₀ p).mp H).le (norm_nonneg (deriv g 0))
  apply le_of_mul_le_mul_left _ (show 0 < 2*T by positivity)
  linarith only [M,congrArg (· * ε) Q,mul_le_mul_of_nonneg_right
    (mul_le_mul q k b.le (by positivity)) p.le]

public lemma small_move (h : Sheet g) (u : r < 1) (l : ‖v‖ ≤ r) :
    (1-r)^2 * dist (g v) (g 0) ≤ ‖deriv g 0‖ := by
  have b := l.trans_lt u
  have w := (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr b))).mp
    (Univalent.growth h.ana h.inj b)
  rw [← dist_eq_norm,mul_comm (dist _ _)] at w
  exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr u.le)
    (by linarith only [l]) 2) dist_nonneg).trans w).trans
      (mul_le_of_le_one_right (norm_nonneg _) b.le)

/-- A marked orbit point stays outside the smaller disk also at the
central preimage. The original orbit only needs a fixed buffer. -/
public lemma Missing.stays (a : Missing c) (t : 1 < A) (u : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L d i g v}, 0 < L → L < δ → 0 < d → d ≤ L →
      Chart c d i (linear d) g → (∀ j < i, L ≤ ‖(quad c)^[j] (g 0)‖) →
      ‖v‖ ≤ r → (A*L)^2 ≤ dist (g v) c → L^2 ≤ dist (g 0) c := by
  have e := sub_pos.mpr u
  have b := sub_pos.mpr t
  obtain ⟨δ,q,h⟩ := a.slopes le_rfl (show 0 < (1-r)^2*(A-1) by positivity)
  refine ⟨δ,q,?_⟩
  intro L d i g v o p k l w y m z
  by_contra! D
  have x := h o p k l w y (by rw [one_mul];exact D.le)
  have Y : dist (g v) (g 0) ≤ (A-1)*L^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos e)
    rw [← mul_assoc]
    exact (small_move w.source u m).trans x
  have j := one_lt_pow₀ t (by decide : (2:ℕ) ≠ 0)
  linarith only [mul_le_mul_of_nonneg_right (show A ≤ A^2 by nlinarith only [t])
    (sq_nonneg L),z,D,Y,dist_triangle (g v) (g 0) c]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
