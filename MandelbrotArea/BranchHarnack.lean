module

public import MandelbrotArea.BranchLower
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transport of an upper bound on the product of separation and squared derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

open Preimages Carve.Clearance

public theorem harnack {T : ℝ} (p : 0 < R) (b : 0 < B) (a : 1 < A)
    (u : AnalyticOnNhd ℂ f (ball c R)) (h : ∀ x ∈ ball c R, 1 ≤ B * ‖f x‖)
    (v : B * ‖f c‖ ≤ A) (m : z ∈ ball c R)
    (t : dist c z ≤ T * (R-dist c z)) :
    ‖f z‖ ≤ Real.exp (2*Real.log A*T) * ‖f c‖ := by
  have l (x) (d : x ∈ ball c R) : 0 < ‖f x‖ :=
    pos_of_mul_pos_right (one_pos.trans_le (h x d)) b.le
  obtain ⟨g,j,_,e⟩ := u.exists_log fun x d ↦ norm_pos_iff.mp (l x d)
  have w : c ∈ ball c R := mem_ball_self p
  have d (x) (y : x ∈ ball c R) : Real.log ‖f x‖ = (g x).re := by
    rw [e _ y,Complex.norm_exp,Real.log_exp]
  have r : AnalyticOnNhd ℂ (fun x ↦ g c - g x) (ball c R) :=
    fun x y ↦ analyticAt_const.sub (j x y)
  have k := from_real p (Real.log_pos a) r (sub_self _) (by
    intro x y
    have h₀ := Real.log_nonneg (h x y)
    have h₁ := Real.log_le_log (mul_pos b (l c w)) v
    rw [Real.log_mul b.ne' (l _ y).ne',d _ y] at h₀
    rw [Real.log_mul b.ne' (l _ w).ne',d _ w] at h₁
    rw [Complex.sub_re]
    linarith) m
  have q : dist c z < R := by rwa [dist_comm,← mem_ball]
  have i := k.trans ((div_le_iff₀ (sub_pos.mpr q)).mpr (show
      2*Real.log A*dist c z ≤ 2*Real.log A*T*(R-dist c z) by
    rw [mul_assoc _ T]
    exact mul_le_mul_of_nonneg_left t (mul_nonneg (by norm_num) (Real.log_pos a).le)))
  have y := (Complex.abs_re_le_norm (g c - g z)).trans i
  rw [Complex.sub_re,abs_le] at y
  rw [e _ w,e _ m,Complex.norm_exp,Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  linarith

public theorem floor_travel (l : 0 ≤ L) (u : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c y x : ℂ} {R D r : ℝ} {n i : ℕ} {g Y : ℂ → ℂ},
    c ∉ attracting → 0 < D → r + 7*D ≤ R → r ≤ D*L → clear c R n → Pull c R n g →
    x ∈ closedBall c r → Near x (g x) n B → i < n → Pull c R i Y →
    y ∈ ball c (r+D) → 1 ≤ K * ‖gauge y (g y) (Y y) n‖ := by
  obtain ⟨K,b,w⟩ := near_travel (L+1) u
  let ε := 1/(32*(L+1+1))
  have p : 0 < ε := by unfold ε; positivity
  have q : ε ≤ 1/2 := by unfold ε; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨10^120 * K / ε,by have := one_pos.trans_le b; positivity,?_⟩
  intro c y x R D r n i g Y s o a m h t v k j d e
  have a₀ : closedBall c r ⊆ closedBall c (r+D) := closedBall_subset_closedBall (by linarith)
  have a₁ : ball y D ⊆ ball c R :=
    ball_subset_ball' (by linarith only [mem_ball.mp e,a,o])
  have a₂ : clear y D n := fun _ u ↦ h _ (a₁ u)
  have a₃ : dist c y ≤ (L+1)*D := by rw [dist_comm]; linarith only [mem_ball.mp e,m]
  have g₁ := w o (by linarith only [a] : r+D+6*D ≤ R) (by linarith only [m])
    h t (a₀ v) (ball_subset_closedBall e) k
  have g₂ := exterior s a₂ o (by linarith : 0 ≤ L+1) a₃
  have g₃ := mem_ball_self (x:=y) o
  have z := g₁.floor p q g₂ (a₂ _ g₃) (t.ends _ (a₁ g₃)) ⟨i,j,d.ends _ (a₁ g₃)⟩
  rwa [div_mul_eq_mul_div,le_div_iff₀ p,one_mul]

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
