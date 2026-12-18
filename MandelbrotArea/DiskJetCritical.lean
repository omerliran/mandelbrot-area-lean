module

public import MandelbrotArea.LandingRemove
public import MandelbrotArea.DiskJetRadical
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
# An analytic reciprocal excludes every earlier critical contact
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

public lemma bounded_point (s : c ∈ M) (h : Pull c R n g) (u : x ∈ ball c R)
    (l : j < n) : ‖Periods.point x (g x) j‖ ≤ 4 :=
  Span.pull_bound (g:=Rigidity.point g j) (x:=x) s (Nat.sub_pos_of_lt l) (Rigidity.marks h l.le) u

public lemma upper_weight (s : c ∈ M) (h : Pull c R n g)
    (u : x ∈ ball c R) (l : j ≤ n) : ‖mulAt x (g x) j‖ ≤ 8^j := by
  induction j with
  | zero => change ‖(1:ℂ)‖ ≤ _;simp
  | succ j ih =>
    rw [mulAt_step,norm_mul,norm_mul,Complex.norm_two,pow_succ']
    exact mul_le_mul (by linarith only [bounded_point s h u l]) (ih (by omega))
      (norm_nonneg _) (by norm_num)

public theorem small_weight (s : c ∈ M) (h : Pull c R n g)
    (u : x ∈ ball c R) (l : j < i) (b : i ≤ n) :
    ‖mulAt x (g x) i‖ ≤ 8^i * ‖(quad x)^[j] (g x)‖ := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [mulAt_step,norm_mul,norm_mul,Complex.norm_two,pow_succ']
    rcases (Nat.le_of_lt_succ l).eq_or_lt with m|m
    · subst j
      change 2 * ‖Periods.point x (g x) i‖ * _ ≤ 8 * 8^i * ‖Periods.point x (g x) i‖
      have y := mul_le_mul_of_nonneg_left (upper_weight s h u (Nat.le_of_succ_le b))
        (norm_nonneg (Periods.point x (g x) i))
      linarith only [y,mul_nonneg (norm_nonneg (Periods.point x (g x) i))
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 8) i)]
    rw [mul_assoc (8:ℝ)]
    exact mul_le_mul (by linarith only [bounded_point s h u b]) (ih m (by omega))
      (norm_nonneg _) (by norm_num)

/-- Inside the maximal disk the branch derivative takes values
arbitrarily close to zero, including in the case of a period-one obstacle. -/
public theorem small_inside (s : InfiniteReturns c) (e : (quad c)^[n] z = 0)
    (p : 0 < n) (d : 0 < ε) :
    ∃ R g x, 0 < R ∧ R < reach c z n ∧ Pull c R n g ∧ g c = z ∧
      x ∈ ball c R ∧ ‖mulAt x (g x) n‖ < ε := by
  obtain ⟨H,h⟩ := stops s p e
  obtain ⟨S,b,q,F,u,l,r,_,f,y,a⟩ := h.data
  obtain ⟨x,w,o⟩ := Span.close_at f h.dist_eq (positive s p e) u a
    (show 0 < (ε/8^n)^2 by positivity)
  obtain ⟨R,j₀,j₁⟩ := exists_between (mem_ball.mp w)
  obtain ⟨g,g₀,g₁⟩ := regular_of_lt s p e j₁
  have i := mem_ball.mpr j₀
  have y₀ : b-1 < n := by omega
  refine ⟨R,g,x,dist_nonneg.trans_lt j₀,j₁,g₀,g₁,i,?_⟩
  have b₁ := Span.align (i:=b) (n:=n) (f:=F) (R:=S)
    (by rwa [show n-b=q by omega]) g₀ (by omega) (j₁.trans u).le (by rwa [g₁]) i
  rw [b₁,show b=b-1+1 by omega,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow] at o
  refine (small_weight s.exceptional_mem.1 g₀ i y₀ le_rfl).trans_lt ?_
  rw [mul_comm,← lt_div_iff₀ (by positivity)]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) o

/-- A holomorphic continuation of even one reciprocal derivative square
forces continuation of the whole preimage branch. -/
public theorem protected_reach (s : InfiniteReturns c) (e : (quad c)^[n] z = 0)
    (p : 0 < n) {G : ℂ → ℂ} (h : AnalyticOnNhd ℂ G (ball c R)) (y : a ≠ 0)
    (b : ∀ {r : ℝ} {g}, 0 < r → r < R → Pull c r n g → g c = z →
      ∃ᶠ x in 𝓝[≠] c, G x * mulAt x (g x) n ^ 2 = a) :
    R ≤ reach c z n := by
  by_contra! u
  obtain ⟨B,v⟩ := (isCompact_closedBall c (reach c z n)).exists_bound_of_continuousOn
    (h.continuousOn.mono (closedBall_subset_ball u))
  let D := max B 1
  have d : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have w := norm_pos_iff.mpr y
  obtain ⟨r,g,x,r₀,l,q,g₀,i,m⟩ := small_inside s e p
    (show 0 < √(‖a‖/D) by positivity)
  have f : AnalyticOnNhd ℂ (fun x ↦ G x * mulAt x (g x) n ^ 2) (ball c r) :=
    fun x p ↦ (h x (ball_subset_ball (l.trans u).le p)).mul ((regular_slope q x p).pow 2)
  have t := f.eqOn_of_preconnected_of_frequently_eq (g:=fun _ ↦ a) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self r₀) (b r₀ (l.trans u) q g₀)
  have k : G x * mulAt x (g x) n ^ 2 = a := t i
  have a₀ : ‖G x‖ ≤ D :=
    (v _ (ball_subset_closedBall (ball_subset_ball l.le i))).trans (le_max_left _ _)
  have a₁ := mul_le_mul_of_nonneg_right a₀ (sq_nonneg ‖mulAt x (g x) n‖)
  have a₂ : ‖a‖ ≤ D * ‖mulAt x (g x) n‖^2 := by
    rw [← k,norm_mul,norm_pow]
    exact a₁
  rw [Real.lt_sqrt (norm_nonneg _),lt_div_iff₀ d,mul_comm] at m
  exact m.not_ge a₂

end Landing

end
end MandelbrotArea.Periods.Ramified
