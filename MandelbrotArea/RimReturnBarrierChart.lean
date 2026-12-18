module

public import MandelbrotArea.RimReturnBarrierSlope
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
# Two omitted values on a corridor from a critical value to its return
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

namespace Barrier

public lemma regular (h : ∀ j < n, (quad c)^[j] x ≠ 0) :
    deriv ((quad c)^[n]) x ≠ 0 := by
  rw [(state c x n).2.deriv]
  change mulAt c x n ≠ 0
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    rw [mulAt_step]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (h _ (Nat.lt_succ_self _)))
      (ih (fun j b ↦ h j (Nat.lt_succ_of_lt b)))

@[expose] public def profile (c y : ℂ) (n : ℕ) (g : ℂ → ℂ) (z : ℂ) :=
  ((quad c)^[n] (g z)-c)/(y-c)

public lemma derivative (h : Sheet g) (m : z ∈ disk) :
    deriv (profile c y n g) z = (deriv ((quad c)^[n]) (g z)*deriv g z)/(y-c) := by
  have D := ((state c (g z) n).2.comp z (h.ana z m).differentiableAt.hasDerivAt)
  rw [(state c (g z) n).2.deriv]
  exact ((D.sub_const c).div_const (y-c)).deriv

public lemma zero_test (l : 0 < n) (h : ∀ j < n, (quad c)^[j] x ≠ 0) :
    (quad c)^[n] x ≠ c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [iterate_succ_apply',quad,Ne,add_eq_right]
  exact pow_ne_zero _ (h m (Nat.lt_succ_self _))

public lemma clean (p : Sheet g) (e : y ≠ c) (l : 0 < n)
    (k : (quad c)^[m] y = 0)
    (w : ∀ j ≤ m+n, ∀ z ∈ disk, (quad c)^[j] (g z) ≠ 0) :
    Omits (profile c y n g) 0 1 ∧ ∀ z ∈ disk, deriv (profile c y n g) z ≠ 0 := by
  have a (z) (f : z ∈ disk) (j) (b : j < n) : (quad c)^[j] (g z) ≠ 0 :=
    w j (by omega) z f
  have b := sub_ne_zero.mpr e
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro z v
    have H : AnalyticAt ℂ ((quad c)^[n] ∘ g) z :=
      ((Envelope.entire c n).analyticAt _).comp (p.ana z v)
    exact (H.sub analyticAt_const).div_const
  · exact fun z v ↦ div_ne_zero (sub_ne_zero.mpr (zero_test l (a z v))) b
  · intro z v h
    have d : (quad c)^[n] (g z) = y := sub_left_inj.mp ((div_eq_one_iff_eq b).mp h)
    apply w (m+n) le_rfl z v
    rw [iterate_add_apply,d,k]
  intro z v
  rw [derivative p v]
  exact div_ne_zero (mul_ne_zero (regular (a z v))
    (p.inj.deriv_ne_zero isOpen_ball v (p.ana _ v))) b

end Barrier

namespace Barrier

public lemma amplitude (h : Sheet g) (b : g 0 = c) (e : dist (critical n c) c = R)
    (x : ‖deriv g 0‖ ≤ 1024*R) (l : 0 < R) (u : 0 < η)
    (p : η*R ≤ dist y c) :
    ‖profile c y n g 0‖ ≤ 1/η ∧
      ‖deriv (profile c y n g) 0‖ ≤ 1024*‖dyn c n‖/η := by
  have d := (mul_pos u l).trans_le p
  constructor
  · rw [profile,b,← critical_eq,norm_div,← dist_eq_norm,← dist_eq_norm,e,
      div_le_div_iff₀ d u]
    linarith only [p]
  rw [derivative h origin,b,(state c c n).2.deriv,norm_div,norm_mul,← dist_eq_norm]
  change ‖dyn c n‖ * _ / dist y c ≤ _
  rw [div_le_div_iff₀ d u]
  linarith only [mul_le_mul_of_nonneg_left x (show 0 ≤ ‖dyn c n‖*η by positivity),
    mul_le_mul_of_nonneg_left p (show 0 ≤ 1024*‖dyn c n‖ by positivity)]

public lemma trap (h : Sheet g) (b : g 0 = c) (t : ‖v‖ ≤ r) (u : r < α) (q : α < 1)
    (l : g v = critical n c) (e : dist (critical n c) c = R)
    (o : 0 < R) (p : 0 < K) (y₀ : y ≠ c) (z : dist y c ≤ K*R)
    (N : ∀ x ∈ closedBall 0 α,
      dist (profile c y n g x) (profile c y n g 0) ≤ (α-r)*(1-r)^3/(64*K)) :
    c ∈ test n := by
  let κ := (α-r)*(1-r)^3/64
  have A := sub_pos.mpr u
  have B := sub_pos.mpr (u.trans q)
  have C : 0 < κ := by unfold κ; positivity
  have v₀ := small_move h (u.trans q) t
  rw [b,l,e] at v₀
  apply disk_attracts (show 0 < κ*R by positivity)
    (show κ*R < 2*(κ*R) by linarith only [mul_pos C o]) (z:=critical n c)
  intro z₀ z₁
  have H : z₀ ∈ ball (g v) ((α-r)*(1-r)*‖deriv g 0‖/32) := by
    rw [l]
    apply ball_subset_ball _ z₁
    unfold κ
    linarith only [mul_le_mul_of_nonneg_left v₀ (mul_pos A B).le]
  obtain ⟨x,m,rfl⟩ := Overlap.room h u q t H
  have D := N x m
  rw [dist_eq_norm,profile,profile,b,← sub_div,sub_sub_sub_cancel_right,norm_div,
    ← dist_eq_norm,← critical_eq,← dist_eq_norm,div_le_iff₀ (dist_pos.mpr y₀)] at D
  apply mem_closedBall.mpr
  refine (D.trans (mul_le_mul_of_nonneg_left z (by positivity))).trans_eq ?_
  unfold κ
  field_simp

end Barrier

/-- A disk covering a return with bounded normalized size must contain
a precritical point by a specified depth when the return derivative
is small. There is no restriction on earlier critical values. -/
public theorem Barrier.in_chart (s : InfiniteReturns c) (w : 0 < r) (u : r < 1)
    (k : 0 < K) (t : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n g v y m}, 0 < R → 0 < n →
      dist (critical n c) c = R → ‖dyn c n‖ < δ →
      Sheet g → g 0 = c → ‖deriv g 0‖ ≤ 1024*R → ‖v‖ ≤ r → g v = critical n c →
      (quad c)^[m] y = 0 → η*R ≤ dist y c → dist y c ≤ K*R →
      ∃ j ≤ m+n, ∃ z ∈ disk, (quad c)^[j] (g z) = 0 := by
  classical
  let α := (r+1)/2
  have A : r < α := by unfold α; linarith only [u]
  have B : α < 1 := by unfold α; linarith only [u]
  have C := sub_pos.mpr A
  have E := sub_pos.mpr u
  obtain ⟨ε,p,h⟩ := Barrier.small (w.trans A) B
    (show 0 < (α-r)*(1-r)^3/(64*K) by positivity) (le_max_left 1 (1/η))
  refine ⟨ε*η/1024,by positivity,?_⟩
  intro R n g v y m o l e d g₀ b x q D Y M N
  by_contra! W
  have y₀ := dist_pos.mp ((mul_pos t o).trans_le M)
  obtain ⟨a,f⟩ := Barrier.clean g₀ y₀ l Y W
  obtain ⟨z,Z⟩ := Barrier.amplitude g₀ b e x o t M
  have j := h a (z.trans (le_max_right _ _)) f
    (Z.trans_lt ((div_lt_iff₀ t).mpr (by linarith only [d])))
  exact no_short s n n le_rfl (Barrier.trap g₀ b q A B D e o k y₀ N j)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
