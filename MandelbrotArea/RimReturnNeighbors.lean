module

public import MandelbrotArea.RimReturnAngular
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
# The nearest previous critical value at a small return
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

/-- Take the last earlier visit inside a prescribed radius R, with
the terminal modulus allowed to exceed R by a fixed small amount.
A bounded quotient then forces an angularly close predecessor. -/
public theorem Missing.directed (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (t : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n R}, 0 < R → ‖critical n c‖ < δ →
      ‖critical n c‖ ≤ 2*R →
      ‖critical n c‖^2 ≤ R^2 + (ε*‖critical n c‖)^2/4 →
      (∀ k ≤ n, size c k ≤ R → ‖dyn c (n+1)‖ ≤ K*‖dyn c k‖) →
      R ≤ 2*‖critical n c‖ →
      ∃ j < n, dist (critical j c) (critical n c) < ε*‖critical n c‖ := by
  obtain ⟨δ,b,h⟩ := a.near_record s e 2 (half_pos t)
  refine ⟨δ,b,?_⟩
  intro n R p z y v u d
  let Q := fun k ↦ size c k ≤ R
  let k := Nat.findGreatest Q n
  have l : k ≤ n := Nat.findGreatest_le _
  have q : size c k ≤ R := Nat.findGreatest_spec (Nat.zero_le n) (show Q 0 by
    simpa [Q,size] using p.le)
  let m := n-k
  have w : n+1 = m+k+1 := by unfold m;omega
  have Y := (div_le_iff₀ (norm_pos_iff.mpr (s.nonzero k))).mpr (u _ l q)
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
    have G : R < size c (i+k+1) := lt_of_not_ge
      (Nat.findGreatest_is_greatest (P:=Q) (n:=n) (k:=i+k+1)
        (by change k < _;omega) (by omega))
    rw [size,zero_start] at G
    exact ⟨by linarith only [G,y],v.trans
      (add_le_add_left (pow_le_pow_left₀ p.le G.le 2) _)⟩
  have H : dist (quad c ((quad c)^[k] 0)) c ≤ (2*‖critical n c‖)^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (q.trans d) _
  obtain ⟨i,f,B⟩ := h (norm_pos_iff.mpr (s.no_center n)) z j E H (by linarith only [Y])
  rw [V] at B
  exact ⟨_,by omega,B⟩

public theorem Missing.neighbor (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (l : ε ≤ 1) (t : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n R}, 0 < R → ‖critical n c‖ < δ →
      ‖critical n c‖ ≤ 2*R →
      ‖critical n c‖^2 ≤ R^2 + (ε*‖critical n c‖)^2/4 →
      (∀ k ≤ n, size c k ≤ R → ‖dyn c (n+1)‖ ≤ K*‖dyn c k‖) →
      R ≤ 2*‖critical n c‖ →
      ∃ j < n, dist (critical j c) (critical n c) < ε*‖critical n c‖ ∧
        ‖dyn c (j+1)‖ ≤ 16 * ‖dyn c (n+1)‖ := by
  obtain ⟨δ,b,h⟩ := a.directed s e t
  refine ⟨δ,b,?_⟩
  intro n R p z y v u d
  obtain ⟨i,f,g⟩ := h p z y v u d
  obtain ⟨j,q⟩ := nearest c n ((Nat.zero_le _).trans_lt f)
  have B := (q.2 _ f).trans_lt g
  have W : ‖critical j c‖ ≤ 2*‖critical n c‖ := by
    have m := dist_triangle (critical j c) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at m
    linarith only [m,B,mul_le_of_le_one_left (norm_nonneg (critical n c)) l]
  refine ⟨j,q.1,B,?_⟩
  rw [dyn_succ,dyn_succ,norm_mul,norm_mul,norm_mul,norm_mul]
  have H := mul_le_mul (mul_le_mul_of_nonneg_left W (norm_nonneg (2:ℂ)))
    (q.previous_slope s) (norm_nonneg _) (by positivity)
  linarith only [H]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
