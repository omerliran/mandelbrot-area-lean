module

public import MandelbrotArea.RescaleReciprocalMotion
public import MandelbrotArea.BranchHarnack
public import MandelbrotArea.RimReturnGapFence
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
# A comparison of moving scales throughout a disk free of centers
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

public lemma compare_roots (u : clear c R (n+1)) (h : Core c R r D H)
    (l : i ≤ n) (m : j ≤ n) (a : Pull c R i Y) (g : Pull c R j Z)
    (p : x ∈ closedBall c r) (q : y ∈ closedBall c r)
    (b : 1 ≤ B) (t : dist (Y x) x ≤ B * dist (Z x) x) :
    dist (Y y) y ≤ Punctures.cost H B * dist (Z y) y := by
  have U := l.trans (Nat.le_succ n)
  have V := m.trans (Nat.le_succ n)
  by_cases z : Y x = Z x
  · rw [(agreement u (h.inside p) U V a g z).2 (h.inside q)]
    exact le_mul_of_one_le_left dist_nonneg (cost_one b H)
  have J (v) (d : v ∈ ball c R) : Y v - v ≠ Z v - v := by
    intro e
    exact z ((agreement u d U V a g (sub_left_inj.mp e)).2 (h.inside p))
  rw [dist_eq_norm,dist_eq_norm] at t ⊢
  exact (carry (f:=fun v ↦ Y v-v) (g:=fun v ↦ Z v-v) h p q b
    (a.ana.fun_sub analyticOnNhd_id) (g.ana.fun_sub analyticOnNhd_id)
    (fun _ e ↦ sub_ne_zero.mpr (a.ne u (Nat.lt_succ_of_le l) _ e))
    (fun _ e ↦ sub_ne_zero.mpr (g.ne u (Nat.lt_succ_of_le m) _ e)) J).upper t

@[expose] public def thickness (H : ℝ) :=
  Punctures.cost (2*H) 1 * (32*(H+1)*10^121)

public lemma thickness_pos (t : 1 ≤ H) : 0 < thickness H := by
  have y := one_pos.trans_le (cost_one le_rfl (2*H))
  unfold thickness
  positivity

public lemma Nearest.uniform (basis : Nearest c R n Y) (s : c ∉ attracting)
    (q : 0 < D) (v : r+D ≤ R) (t : 1 ≤ H) (e : r ≤ H*D)
    (h : x ∈ ball c r) (l : i ≤ n) :
    dist (Y x) x ≤ thickness H * ‖critical i x‖^2 := by
  have C : Core c R r D (2*H) := ⟨q,by linarith only [v],by linarith only [e]⟩
  have E : clear x D (n+1) := by
    have b : ball x D ⊆ ball c R :=
      ball_subset_ball' (by linarith only [mem_ball.mp h,v])
    exact fun t y ↦ basis.free t (b y)
  have w := Clearance.exterior s E q (zero_le_one.trans t)
    (by rw [dist_comm];exact (mem_ball.mp h).le.trans e)
  have o : 1/(32*(H+1)) ≤ 1/2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [t])
  obtain ⟨y,⟨j,m,r⟩,a⟩ := Clearance.earlier w (by positivity) o (Nat.lt_succ_of_le l)
  obtain ⟨Z,u,rfl⟩ := Punctures.extend basis.free (C.inside (ball_subset_closedBall h)) m.le r
  obtain ⟨k,M,F⟩ := basis.root
  have b := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_ball.mp h).le)
  have J := compare_roots basis.free C M (Nat.le_of_lt_succ m) F u b
    (ball_subset_closedBall h) le_rfl (by rw [one_mul];exact basis.least _ ⟨_,by omega,u.ends _ (C.inside b)⟩)
  rw [one_div,inv_mul_le_iff₀ (by positivity)] at a
  unfold thickness
  linarith only [J,mul_le_mul_of_nonneg_left a (zero_le_one.trans (cost_one le_rfl (2*H)))]

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
