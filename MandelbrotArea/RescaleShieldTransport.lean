module

public import MandelbrotArea.RescaleRootComparison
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
# Transporting a critical orbit value relative to a nearest preimage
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

open Ramified.Landing.FullPull.Gap

@[expose] public def ratioBound (H B : ℝ) :=
  Real.exp (2*Real.log (thickness H * B + 1)*H) * B

public lemma ratio_one (t : 1 ≤ H) (b : 1 ≤ B) : 1 ≤ ratioBound H B := by
  have y := mul_pos (thickness_pos t) (one_pos.trans_le b)
  apply one_le_mul_of_one_le_of_one_le _ b
  exact Real.one_le_exp_iff.mpr (mul_nonneg
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [y]))) (zero_le_one.trans t))

public theorem Nearest.moved (basis : Nearest c R n Y) (s : c ∉ attracting)
    (q : 0 < D) (v : r+D ≤ R) (t : 1 ≤ H) (e : r ≤ H*D)
    (h : dist a c + D ≤ r) (l : i ≤ n) (b : 1 ≤ B)
    (u : ‖critical i c‖^2 ≤ B*dist (Y c) c) :
    ‖critical i a‖^2 ≤ ratioBound H B * dist (Y a) a := by
  let F (x : ℂ) := critical i x^2/(Y x-x)
  have P : 0 < r := by linarith only [q,h,dist_nonneg (x:=a) (y:=c)]
  have W : ball c r ⊆ ball c R := ball_subset_ball (by linarith only [q,v])
  have U : AnalyticOnNhd ℂ F (ball c r) := by
    intro x y
    exact (((critical_entire i).analyticAt x).pow 2).div
      ((basis.ana _ (W y)).sub analyticAt_id) (basis.nonzero (W y))
  have G (x) (j : x ∈ ball c r) : 1 ≤ thickness H * ‖F x‖ := by
    have L := basis.uniform s q v t e j l
    rw [dist_eq_norm] at L
    unfold F
    rw [norm_div,norm_pow,← mul_div_assoc,
      le_div_iff₀ (norm_pos_iff.mpr (basis.nonzero (W j))),one_mul]
    exact L
  have B₀ : ‖F c‖ ≤ B := by
    unfold F
    rw [norm_div,norm_pow,div_le_iff₀
      (norm_pos_iff.mpr (basis.nonzero (mem_ball_self basis.pos))),← dist_eq_norm]
    exact u
  have o := thickness_pos t
  have m : a ∈ ball c r := mem_ball.mpr (by linarith only [h,q])
  have j : dist c a ≤ H*(r-dist c a) := by
    rw [dist_comm]
    linarith only [e,h,q,mul_le_mul_of_nonneg_left h (zero_le_one.trans t)]
  have J := Contacts.harnack (A:=thickness H*B+1) P o
    (by linarith only [mul_pos o (one_pos.trans_le b)]) U G
    (by linarith only [mul_le_mul_of_nonneg_left B₀ o.le]) m j
  have E : ‖F a‖ ≤ ratioBound H B :=
    J.trans (mul_le_mul_of_nonneg_left B₀ (Real.exp_pos _).le)
  unfold F at E
  rwa [norm_div,norm_pow,div_le_iff₀
    (norm_pos_iff.mpr (basis.nonzero (W m))),← dist_eq_norm] at E

/-- If the initial part of a critical relation stays comparable to
the smallest precritical scale, the complementary part supplies a
root at that scale already at the original parameter. -/
public theorem split_close (p : 0 < δ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c a : ℂ} {R : ℝ} {n i j : ℕ}, c ∉ attracting →
      0 < R → clear c R (n+1) → i ≤ n → j ≤ n →
      (∀ z ∈ zeros c n, ‖critical i c‖^2 ≤ B * dist z c) →
      (1+δ)*dist a c ≤ R → critical (i+1+j) a = 0 →
      ∃ z, (quad c)^[j] z = 0 ∧ ∀ y ∈ zeros c n, dist z c ≤ C * dist y c := by
  let H := 1+2/δ
  have t : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have O := ratio_one t b
  refine ⟨Punctures.cost (2*H) (ratioBound H B),cost_one O _,?_⟩
  intro c a R n i j s P u l m y h U
  have d : 0 < dist a c := dist_pos.mpr fun e ↦ by
    subst a
    exact LocalSize.no_zero s _ U
  let D := δ/2 * dist a c
  have q : 0 < D := by unfold D;positivity
  let r := dist a c + D
  have v : r+D ≤ R := by unfold r D;linarith only [h]
  have e : r ≤ H*D := by unfold r H D; exact le_of_eq (by field_simp;ring)
  have F : Core c R r D (2*H) := ⟨q,by linarith only [v],by linarith only [e]⟩
  have W : a ∈ closedBall c r := mem_closedBall.mpr (le_add_of_nonneg_right q.le)
  have V : c ∈ closedBall c r := mem_closedBall_self (add_pos d q).le
  obtain ⟨Y,basis⟩ := nearest P u
  have A := basis.moved s q v t e le_rfl l b (y _ basis.member)
  have L : (quad a)^[j] (critical (i+1) a) = 0 := by
    rw [critical_eq,← iterate_add_apply,Nat.add_comm,← critical_eq,U]
  obtain ⟨Z,g,w⟩ := Punctures.extend u (F.inside W) (m.trans (Nat.le_succ n)) L
  obtain ⟨k,o,G⟩ := basis.root
  have N : dist (Z a) a ≤ ratioBound H B * dist (Y a) a := by
    rw [w,square_distance]
    exact A
  have Q := compare_roots u F m o g G W V O N
  refine ⟨_,g.ends _ (F.inside V),?_⟩
  exact fun x T ↦ Q.trans
    (mul_le_mul_of_nonneg_left (basis.least x T) (zero_le_one.trans (cost_one O _)))

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
