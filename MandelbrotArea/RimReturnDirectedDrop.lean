module

public import MandelbrotArea.RimReturnNeighbors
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
# Derivative descent in an angular neighborhood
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

/-- Take the last visit to the union of a central disk and a ball
around the endpoint. Its derivative is arbitrarily small compared to
that at the endpoint. If earlier central derivatives have a lower
bound, the visit is in the second ball and outside the first. -/
public theorem Missing.directed_drop (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (l₀ : ε ≤ 1) (t : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n R}, 0 < R → ‖critical n c‖ < δ →
      ‖critical n c‖ ≤ 2*R →
      ‖critical n c‖^2 ≤ R^2 + (ε*‖critical n c‖)^2/4 →
      (∀ k ≤ n, size c k ≤ R → ‖dyn c (n+1)‖ ≤ K*‖dyn c k‖) →
      R ≤ 2*‖critical n c‖ →
      ∃ j < n, R < ‖critical j c‖ ∧
        dist (critical j c) (critical n c) < ε*‖critical n c‖ ∧
        K * ‖dyn c (j+1)‖ < ‖dyn c (n+1)‖ := by
  obtain ⟨δ,b,h⟩ := a.near_record s e 2 (half_pos t)
  refine ⟨δ,b,?_⟩
  intro n R p z y v u d
  let Q := fun k ↦ size c k ≤ R ∨ dist ((quad c)^[k] 0) (critical n c) < ε*‖critical n c‖
  let k := Nat.findGreatest Q n
  have l : k ≤ n := Nat.findGreatest_le _
  have q : Q k := Nat.findGreatest_spec (Nat.zero_le n)
    (Or.inl (by simpa [size] using p.le))
  have q₀ : size c k ≤ 2*‖critical n c‖ := by
    rcases q with q|q
    · exact q.trans d
    have W := dist_triangle ((quad c)^[k] 0) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at W
    unfold size
    linarith only [W,q,mul_le_of_le_one_left (norm_nonneg (critical n c)) l₀]
  have G (i : ℕ) (a : k < i) (b : i ≤ n) :
      R < size c i ∧ ε * ‖critical n c‖ ≤ dist ((quad c)^[i] 0) (critical n c) := by
    have h₀ : ¬Q i := Nat.findGreatest_is_greatest a b
    unfold Q at h₀
    push Not at h₀
    exact h₀
  suffices B : K * ‖dyn c k‖ < ‖dyn c (n+1)‖ by
    have Y : R < size c k := lt_of_not_ge (fun m ↦ B.not_ge (u _ l m))
    have T := q.resolve_left Y.not_ge
    cases hk : k with
    | zero =>
      simp [hk,size] at Y
      exact (p.asymm Y).elim
    | succ j =>
      rw [hk] at l B Y T
      rw [size,zero_start] at Y
      rw [zero_start] at T
      exact ⟨j,by omega,Y,T,B⟩
  by_contra! h₁
  let m := n-k
  have w : n+1 = m+k+1 := by unfold m;omega
  have Y := (div_le_iff₀ (norm_pos_iff.mpr (s.nonzero k))).mpr h₁
  rw [Landing.ratio s w,size,zero_start] at Y
  have j : (quad c)^[m] (quad c ((quad c)^[k] 0)) = critical n c := by
    rw [← iterate_succ_apply' (quad c),← iterate_add_apply,
      show m+(k+1) = n+1 by omega,zero_start]
  have V (i : ℕ) : (quad c)^[i] (quad c ((quad c)^[k] 0)) = critical (i+k) c := by
    rw [← iterate_succ_apply' (quad c),← iterate_add_apply,show i+k.succ = i+k+1 by omega,zero_start]
  have E (i) (b : i < m) :
      ‖critical n c‖ ≤ 2*‖(quad c)^[i] (quad c ((quad c)^[k] 0))‖ ∧
      ‖critical n c‖^2 ≤ ‖(quad c)^[i] (quad c ((quad c)^[k] 0))‖^2 +
        (ε*‖critical n c‖)^2/4 := by
    rw [V]
    have G := (G (i+k+1) (by omega) (by omega)).1
    rw [size,zero_start] at G
    exact ⟨by linarith only [G,y],v.trans
      (add_le_add_left (pow_le_pow_left₀ p.le G.le 2) _)⟩
  have H : dist (quad c ((quad c)^[k] 0)) c ≤ (2*‖critical n c‖)^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) q₀ _
  obtain ⟨i,f,B⟩ := h (norm_pos_iff.mpr (s.no_center n)) z j E H (by linarith only [Y])
  rw [V] at B
  have J := (G (i+k+1) (by omega) (by omega)).2
  rw [zero_start] at J
  exact B.not_ge J

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
