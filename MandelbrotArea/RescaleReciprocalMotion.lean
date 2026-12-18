module

public import MandelbrotArea.RescaleNearestMotion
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
# Bounded reciprocals of every critical value in the moving scale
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

@[expose] public def scaleCost := Punctures.cost 2 1 * (64*10^121+1)

public lemma scale_one : 1 ≤ scaleCost := by
  unfold scaleCost
  exact one_le_mul_of_one_le_of_one_le (cost_one le_rfl _) (by norm_num)

namespace Nearest
variable (basis : Nearest c R n Y)
include basis

public lemma inner (h : x ∈ ball c (R/2)) : x ∈ ball c R :=
  ball_subset_ball (half_le_self basis.pos.le) h

public lemma bound (s : c ∉ attracting) (h : x ∈ ball c (R/2)) (l : i ≤ n) :
    dist (Y x) x ≤ Punctures.cost 2 1 * (64*10^121) * ‖critical i x‖^2 := by
  have C : clear x (R/2) (n+1) := by
    have b : ball x (R/2) ⊆ ball c R :=
      ball_subset_ball' (by linarith only [mem_ball.mp h])
    exact fun t y ↦ basis.free t (b y)
  have e : dist c x ≤ 1*(R/2) := by rw [one_mul,dist_comm];exact (mem_ball.mp h).le
  have w := Clearance.exterior s C (half_pos basis.pos) zero_le_one e
  obtain ⟨y,⟨j,m,q⟩,a⟩ := Clearance.earlier w (by norm_num) (by norm_num) (Nat.lt_succ_of_le l)
  obtain ⟨Z,t,rfl⟩ := Punctures.extend basis.free (basis.inner h) m.le q
  have U := basis.moves (ball_subset_closedBall h) (Nat.le_of_lt_succ m) t
  have d := zero_le_one.trans (cost_one le_rfl (2:ℝ))
  norm_num at a
  linarith only [U,mul_le_mul_of_nonneg_left a d]

public lemma displacement (s : c ∉ attracting) (h : x ∈ ball c (R/2))
    (l : i ≤ n) (m : j ≤ n) (t : Pull c R j Z) :
    ‖(Y x-x)/critical i x^2 - (Y x-x)/(Z x-x)‖ ≤ scaleCost := by
  have u := norm_pos_iff.mpr (basis.free _ (basis.inner h) i (Nat.lt_succ_of_le l))
  have v := norm_pos_iff.mpr (sub_ne_zero.mpr
    (t.ne basis.free (Nat.lt_succ_of_le m) _ (basis.inner h)))
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_div,norm_pow]
  have a := (div_le_iff₀ (pow_pos u 2)).mpr
    (show ‖Y x-x‖ ≤ Punctures.cost 2 1*(64*10^121)*‖critical i x‖^2 by
      rw [← dist_eq_norm];exact basis.bound s h l)
  have e := basis.moves (ball_subset_closedBall h) m t
  rw [dist_eq_norm,dist_eq_norm] at e
  exact (add_le_add a ((div_le_iff₀ v).mpr e)).trans_eq (by unfold scaleCost;ring)

end Nearest

public lemma at_contact (p : 0 < R) (u : AnalyticOnNhd ℂ f (ball c (R/2)))
    (w : ∀ x ∈ ball c (R/2), ‖f x‖ ≤ scaleCost)
    (v : a ∈ ball c (R/2)) (e : f a = 0) :
    R * ‖f c‖ ≤ 4*scaleCost * dist a c := by
  have t : MapsTo f (ball c (R/2)) (closedBall (f c) (2*scaleCost)) := by
    intro x k
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith only [w _ k,w _ (mem_ball_self (half_pos p))])
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball u.differentiableOn t v
  rw [e,dist_zero_left,div_mul_eq_mul_div,le_div_iff₀ (half_pos p)] at h
  linarith only [h]

public lemma invert_difference (u : x ≠ 0) (v : y ≠ 0) :
    ‖z/x-z/y‖ * (‖x‖*‖y‖) = ‖z‖ * ‖x-y‖ := by
  rw [← norm_mul x y,← norm_mul _ (x*y),norm_sub_rev x y]
  rw [show (z/x-z/y)*(x*y)=z*(y-x) by field_simp,norm_mul]

public theorem Nearest.encounter (basis : Nearest c R n Y) (s : c ∉ attracting)
    (l : i ≤ n) (m : j ≤ n) (t : Pull c R j Z)
    (v : a ∈ ball c (R/2)) (e : critical (i+1) a = Z a) :
    R * dist (Y c) c * dist (critical (i+1) c) (Z c) ≤
      4*scaleCost * dist a c * (‖critical i c‖^2 * dist (Z c) c) := by
  let F (x : ℂ) := (Y x-x)/critical i x^2 - (Y x-x)/(Z x-x)
  have U : AnalyticOnNhd ℂ F (ball c (R/2)) := by
    intro x h
    have u := basis.inner h
    have y := (basis.ana _ u).sub (analyticAt_id (𝕜:=ℂ) (z:=x))
    have g := (critical_entire i).analyticAt x
    exact (y.div (g.pow 2) (pow_ne_zero 2 (basis.free _ u i (Nat.lt_succ_of_le l)))).sub
      (y.div ((t.ana _ u).sub analyticAt_id) (sub_ne_zero.mpr
        (t.ne basis.free (Nat.lt_succ_of_le m) _ u)))
  have q : F a = 0 := by
    unfold F
    rw [← e,critical,add_sub_cancel_right,sub_self]
  have h := at_contact basis.pos U (fun x u ↦ basis.displacement s u l m t) v q
  have z := mem_ball_self (x:=c) basis.pos
  have E := invert_difference (z:=Y c-c)
    (pow_ne_zero 2 (basis.free c z i (Nat.lt_succ_of_le l)))
    (sub_ne_zero.mpr (t.ne basis.free (Nat.lt_succ_of_le m) c z))
  rw [norm_pow,← dist_eq_norm (Y c) c,← dist_eq_norm (Z c) c,show critical i c^2-(Z c-c) =
    critical (i+1) c-Z c by rw [critical];ring,← dist_eq_norm (critical (i+1) c) (Z c)] at E
  change ‖F c‖ * _ = _ at E
  rw [mul_assoc R,← E,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Every decomposition of a new critical relation into two blocks
gives a comparison with a precritical point at the original parameter. -/
public theorem split (s : c ∉ attracting) (p : 0 < R) (u : clear c R (n+1))
    (l : i ≤ n) (m : j ≤ n) (v : a ∈ ball c (R/2))
    (e : critical (i+1+j) a = 0) (w : ∀ y ∈ zeros c n, d ≤ dist y c) :
    ∃ z, (quad c)^[j] z = 0 ∧ R*d*dist (critical (i+1) c) z ≤
      4*scaleCost*dist a c*(‖critical i c‖^2*dist z c) := by
  obtain ⟨Y,b⟩ := nearest p u
  have t : (quad a)^[j] (critical (i+1) a) = 0 := by
    rw [critical_eq,← iterate_add_apply,Nat.add_comm,← critical_eq,e]
  obtain ⟨Z,h,f⟩ := Punctures.extend u (b.inner v) (m.trans (Nat.le_succ n)) t
  refine ⟨Z c,h.ends _ (mem_ball_self p),?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w _ b.member) p.le)
    dist_nonneg).trans (b.encounter s l m h v f.symm)

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
